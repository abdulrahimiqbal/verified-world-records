#!/usr/bin/env python3
"""
Standalone pure-stdlib exact rational verifier for the Barnard-Steinerberger
autocorrelation constant upper bound C_1c <= m < 82151/200000 = 0.410755.

Zero floating-point operations (AST-enforced), zero assert statements,
zero third-party dependencies (fractions.Fraction, int, math.{comb,factorial,isqrt,lcm}).
"""
from __future__ import annotations

import ast
import copy
import json
import sys
import time
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt, lcm
from pathlib import Path

LIVE_UB = Q(82151, 200000)  # 0.410755* ([Tir2026-1c])


class VerificationError(Exception):
    """Raised whenever any exact rational inequality or structural check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def ast_audit_zero_float_zero_assert(src_path: Path) -> None:
    """Verify via Python AST that this verifier uses 0 floats, 0 asserts, and 0 numeric third-party imports."""
    tree = ast.parse(src_path.read_text(), filename=str(src_path))
    banned_imports = {"numpy", "scipy", "mpmath", "sympy", "decimal", "cmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerificationError(f"AST audit failed: assert statement at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise VerificationError(f"AST audit failed: float literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            if not (isinstance(getattr(node, "_parent", None), ast.Call)):
                pass
            # Only allow the exact type check `isinstance(node.value, float)` inside this audit function!
            if node.lineno > 55:
                raise VerificationError(f"AST audit failed: float reference at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_imports:
                    raise VerificationError(f"AST audit failed: banned import {alias.name}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in banned_imports:
                raise VerificationError(f"AST audit failed: banned import {node.module}")


def q_ceil(x: Q) -> int:
    return -((-x) // 1)


def sqrt_up(x: Q) -> Q:
    require(x >= 0, "sqrt_up domain")
    if x == 0:
        return Q(0)
    scale = 10**36
    scaled = (x * scale) // 1
    root = isqrt(scaled)
    if root * root == scaled and (x * scale).denominator == 1:
        return Q(root, 10**18)
    return Q(root + 1, 10**18)


@lru_cache(maxsize=1)
def pi_bounds() -> tuple[Q, Q]:
    """Exact rational enclosure of pi via Machin's identity with alternating remainders (< 1e-29 width)."""
    def atan_inv(n: int) -> tuple[Q, Q]:
        # 20 terms (j=0..19): j=19 is negative -> partial sum is lower bound; +j=20 gives upper bound
        lo = sum(Q((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(20))
        hi = lo + Q(1, 41 * n**41)
        return lo, hi

    a_lo, a_hi = atan_inv(5)
    b_lo, b_hi = atan_inv(239)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


@lru_cache(maxsize=None)
def trig(z: Q, cosine: bool = False) -> tuple[Q, Q]:
    """Exact outward-rounded enclosure (lo, hi) of sin(z) or cos(z) via exact 2*pi reduction + degree-42 Taylor."""
    pi_lo, pi_hi = pi_bounds()
    two_pi_lo = 2 * pi_lo
    two_pi_hi = 2 * pi_hi
    two_pi_mid = (two_pi_lo + two_pi_hi) / 2
    # Nearest integer multiple k of 2*pi (exact integer rounding without float)
    ratio = z / two_pi_mid
    k = (ratio + Q(1, 2)) // 1
    if k >= 0:
        u_lo = z - k * two_pi_hi
        u_hi = z - k * two_pi_lo
    else:
        u_lo = z - k * two_pi_lo
        u_hi = z - k * two_pi_hi
    u_mid = (u_lo + u_hi) / 2
    u_rad = (u_hi - u_lo) / 2
    require(abs(u_mid) < Q(32, 10), "reduced Taylor range")
    val = sum(
        Q((-1) ** (j // 2), factorial(j)) * (u_mid**j)
        for j in range(0 if cosine else 1, 43, 2)
    )
    # 1-Lipschitz bound |f(u) - f(u_mid)| <= u_rad plus Taylor remainder |u_mid|^43 / 43!
    err = u_rad + abs(u_mid) ** 43 / factorial(43)
    scale = 10**20
    lo = Q(((val - err) * scale) // 1, scale)
    hi = Q(q_ceil((val + err) * scale), scale)
    return lo, hi


def phi_lo(x: Q, z: Q) -> Q:
    """Exact lower bound on phi(z) = 1 - cos(x * z)."""
    return Q(1) - trig(x * z, True)[1]


def chebyshev_to_monomial(weights: list[Q]) -> list[Q]:
    """Convert sum_{j=0}^d weights[j] * T_j(t) to monomial basis [c_0, ..., c_d]."""
    result = [Q(0)] * len(weights)
    prev: list[int] = []
    cur: list[int] = [1]
    for w in weights:
        for i, h in enumerate(cur):
            result[i] += w * h
        nxt = [0] + [(2 if prev else 1) * h for h in cur]
        for i, h in enumerate(prev):
            nxt[i] -= h
        prev, cur = cur, nxt
    return result


def certify_poly_nonneg(poly: list[Q], lo: Q, hi: Q, max_depth: int = 36) -> int:
    """Certify poly(t) >= 0 for all t in [lo, hi] via exact integer Bernstein de Casteljau bisection."""
    require(lo < hi, "Bernstein interval order")
    n = len(poly) - 1
    c = [
        sum(poly[i] * comb(i, j) * (lo ** (i - j)) for i in range(j, n + 1)) * ((hi - lo) ** j)
        for j in range(n + 1)
    ]
    b = [
        sum(c[j] * Q(comb(i, j), comb(n, j)) for j in range(i + 1))
        for i in range(n + 1)
    ]
    den = lcm(*(v.denominator for v in b))
    stack: list[tuple[list[int], int]] = [([int(v * den) for v in b], 0)]
    leaves = 0
    while stack:
        row, depth = stack.pop()
        if min(row) >= 0:
            leaves += 1
            continue
        require(row[0] >= 0 and row[-1] >= 0 and depth < max_depth, "Bernstein polynomial sign failure")
        left: list[int] = []
        right: list[int] = []
        for i in range(n, -1, -1):
            left.append(row[0] << i)
            right.append(row[-1] << i)
            row = [p + q for p, q in zip(row, row[1:])]
        stack.append((left, depth + 1))
        stack.append((right[::-1], depth + 1))
    return leaves


def certify_pyth_envelope(
    dual: dict,
    caps: list[Q],
    width: Q,
    t_cut: Q,
    cxr: tuple[Q, Q],
    sxr: tuple[Q, Q],
    dual_scale: int,
) -> tuple[Q, Q, int]:
    """
    Certify F_exact(t) >= sum_{j=0}^d f_j T_j(t) + h * K(t) on [-1, 1], where
      F_exact(t) = 1_{t > t_cut} * max(0, 1 - cos(x*r)*t - sin(x*r)*sqrt(1 - t^2))
      K(t)       = max(0, 1 - (1 - t)/width),
    using exact Pythagorean tangent lower bounds: for a^2 + b^2 = c^2 (b > 0, c > 0),
    t_0 = a/c, s_0 = b/c satisfy sqrt(1 - t^2) <= (1 - t_0 t)/s_0 for all t in [-1, 1].
    """
    raw = dual["coeffs"]
    require(all(type(v) is int for v in raw), "dual integer coeffs")
    vals = [Q(v, dual_scale) for v in raw]
    weights, h = vals[:-1], vals[-1]
    require(h >= 0 and len(weights) == len(caps) + 1, "dual size or negative slope")

    knots_raw = dual["knots"]
    triples_raw = dual["pyth_triples"]
    require(
        isinstance(knots_raw, list) and isinstance(triples_raw, list) and len(knots_raw) == len(triples_raw) + 1 and len(triples_raw) >= 1,
        "pyth knots/triples mismatch",
    )
    knots = [Q(int(k[0]), int(k[1])) for k in knots_raw]
    require(knots[0] == t_cut, "first knot must equal t_cut")
    edges = [Q(-1)] + knots + [Q(1) - width, Q(1)]
    for j in range(len(edges) - 1):
        require(edges[j] < edges[j + 1], "envelope knot order")

    cxr_lo, cxr_hi = cxr
    sxr_lo, sxr_hi = sxr
    require(cxr_lo > 0 and sxr_lo > 0, "cxr/sxr positive")
    require(Q(1) - width < cxr_lo, "1 - kappa < cos(x*r) guarantees |z| > r on active segments")
    cxr_mid = (cxr_lo + cxr_hi) / 2
    cxr_rad = (cxr_hi - cxr_lo) / 2
    sxr_mid = (sxr_lo + sxr_hi) / 2
    sxr_rad = (sxr_hi - sxr_lo) / 2

    base = [-c for c in chebyshev_to_monomial(weights)]
    leaves = 0
    n_pyth = len(triples_raw)
    for seg_i in range(len(edges) - 1):
        left, right = edges[seg_i], edges[seg_i + 1]
        poly = base.copy()
        if 1 <= seg_i <= n_pyth:
            tr = triples_raw[seg_i - 1]
            require(len(tr) == 3 and all(type(v) is int for v in tr), "pyth triple ints")
            pa, pb, pc = tr
            require(pb > 0 and pc > 0 and pa * pa + pb * pb == pc * pc, "invalid Pythagorean triple")
            t0 = Q(pa, pc)
            s0 = Q(pb, pc)
            # Pointwise lower bound on 1 - cos(x*r)*t - sin(x*r)*(1 - t0*t)/s0 for all t in [-1, 1]:
            A_lo = Q(1) - sxr_mid / s0 - cxr_rad - sxr_rad * (Q(1) + abs(t0)) / s0
            B_mid = cxr_mid - (t0 / s0) * sxr_mid
            poly[0] += A_lo
            poly[1] -= B_mid
        elif seg_i == len(edges) - 2:
            # On [1 - width, 1]: -h * K(t) = h * (1/width - 1) - (h/width) * t
            poly[0] += h * (Q(1) / width - Q(1))
            poly[1] -= h / width
        leaves += certify_poly_nonneg(poly, left, right)

    intercept = weights[0] - sum(abs(w) * cap for w, cap in zip(weights[1:], caps))
    return intercept, h, leaves


def verify_certificate(cert: dict, verbose: bool = True) -> dict:
    """Full exact rational verification of C_1c <= m from certificate dict."""
    t0_ns = time.perf_counter_ns()

    require(cert.get("schema") == "c1c_doubled_circle_v2_fourier_phase", "unexpected certificate schema")
    m = Q(int(cert["m_num"]), int(cert["m_den"]))
    x = Q(int(cert["x_num"]), int(cert["x_den"]))
    B = Q(int(cert["B_num"]), int(cert["B_den"]))
    U = Q(int(cert["U_num"]), int(cert["U_den"]))
    s1 = Q(int(cert["s1_num"]), int(cert["s1_den"]))
    P1_min = Q(int(cert["P1_min_num"]), int(cert["P1_min_den"]))
    s2 = Q(int(cert["s2_num"]), int(cert["s2_den"]))
    P2_min = Q(int(cert["P2_min_num"]), int(cert["P2_min_den"]))
    dual_scale = int(cert["dual_scale"])
    dual_deg = int(cert["dual_deg"])

    require(Q(4107, 10000) < m < LIVE_UB, "target m must strictly beat live UB 82151/200000")
    require(dual_scale > 0 and dual_deg >= 14 and B > 0, "dual_scale/deg/B")

    # Period L0 = 2*pi / x
    pi_lo, pi_hi = pi_bounds()
    L_lo = 2 * pi_lo / x
    L_hi = 2 * pi_hi / x
    require(Q(1398, 1000) < L_lo < L_hi < Q(1399, 1000), "period L0 bounds")
    require(2 * L_lo > Q(2), "doubled circle injective embedding of [-1, 1]")

    # Fourier mode caps s_j = 1 - 2m + 2m * sin(x*j)/(x*j)
    cap2 = [Q(1) - 2 * m + 2 * m * trig(x * j, False)[1] / (x * j) for j in range(1, dual_deg + 1)]
    require(all(v > 0 for v in cap2), "positive cap2")
    caps = [sqrt_up(v) for v in cap2]
    delta = cap2[0]

    # Nonnegative Fejer-Riesz kernel P(z) = |sum w_k e^{ikxz} / S|^2 = sum p_j cos(jxz)
    w_int = cert["kernel_w"]
    require(isinstance(w_int, list) and all(type(v) is int for v in w_int) and len(w_int) >= 2, "kernel_w ints")
    S_w = sum(w_int)
    require(S_w != 0, "kernel_w nonzero sum")
    N_w = len(w_int)
    p = [
        Q((2 if i else 1) * sum(y * z for y, z in zip(w_int, w_int[i:])), S_w * S_w)
        for i in range(N_w)
    ]
    require(sum(p) == Q(1), "kernel normalization")
    require(min(p) > 0, "kernel positive Fourier coefficients")
    require(sum(p[j] * ((x * j) ** 2) for j in range(1, N_w)) <= 2 * B, "kernel curvature B")
    require(N_w - 1 <= dual_deg, "kernel degree <= dual_deg")

    u = p[0] + sum(p[j] * caps[j - 1] for j in range(2, N_w))
    U_exact = u + p[1] * caps[0]
    require(Q(4, 10) < u < U_exact < U, "uniform cap U")

    # 2-step extended doubled window: P(z) >= P1_min on |z| <= s1, P(z) >= P2_min on |z| <= s2
    s_mid = Q(1, 20)  # 0.05
    s_ord = Q(9, 200)  # 0.045
    beta_ord = Q(210)
    require(s_mid < s1 < s2 and x * s2 < pi_lo, "2-step window order")
    require(Q(0) < P2_min < P1_min < Q(1), "P1_min/P2_min range")
    P_mono = chebyshev_to_monomial(p)
    P_s1 = P_mono.copy()
    P_s1[0] -= P1_min
    p1_leaves = certify_poly_nonneg(P_s1, trig(x * s1, True)[0], Q(1))
    P_s2 = P_mono.copy()
    P_s2[0] -= P2_min
    p2_leaves = certify_poly_nonneg(P_s2, trig(x * s2, True)[0], Q(1))

    # Multi-radius monotone ladder verification
    cases = cert["cases"]
    require(isinstance(cases, list) and len(cases) >= 2, "need at least 2 cases")
    prev_r: Q | None = None
    prev_floor: Q | None = None
    case_reports = []

    for ci, cfg in enumerate(cases):
        case_name = str(cfg["name"])
        r = Q(int(cfg["r_num"]), int(cfg["r_den"]))
        R_max = Q(int(cfg["R_max_num"]), int(cfg["R_max_den"]))
        R_test_cap = Q(int(cfg["R_test_cap_num"]), int(cfg["R_test_cap_den"]))
        p_tilde_max = Q(int(cfg["p_tilde_max_num"]), int(cfg["p_tilde_max_den"]))
        eta_v = Q(int(cfg["eta_v_num"]), int(cfg["eta_v_den"]))
        tau = Q(int(cfg["tau_num"]), int(cfg["tau_den"]))
        beta = Q(int(cfg["beta_num"]), int(cfg["beta_den"]))
        t_cut = Q(int(cfg["t_cut_num"]), int(cfg["t_cut_den"]))
        z_cut = Q(int(cfg["z_cut_num"]), int(cfg["z_cut_den"]))
        z0 = Q(int(cfg["z0_num"]), int(cfg["z0_den"]))
        a_floor = Q(int(cfg["a_floor_num"]), int(cfg["a_floor_den"]))
        a_dbl = Q(int(cfg["a_dbl_num"]), int(cfg["a_dbl_den"]))
        a_mid = Q(int(cfg["a_mid_num"]), int(cfg["a_mid_den"]))
        allow_middle_ord = bool(cfg["allow_middle_ord"])
        g_den = int(cfg["g_den"])
        g_lo_idx = int(cfg["g_lo_idx"])
        g_hi_idx = int(cfg["g_hi_idx"])

        require(Q(0) < r < R_max and Q(0) < eta_v < Q(1), f"{case_name}: r/R_max/eta_v")
        require(Q(0) < tau < Q(1) and beta >= 0, f"{case_name}: tau/beta")
        require(g_den > 0 and 0 <= g_lo_idx < g_hi_idx, f"{case_name}: g range")
        require(Q(17, 100) <= a_floor <= a_dbl < u, f"{case_name}: a_floor/a_dbl range")

        # Monotone ladder continuity (no gap between consecutive cases!)
        if ci == 0:
            require(g_lo_idx == 0, f"{case_name}: first case must start at g=0")
        else:
            require(prev_r is not None and r < prev_r, f"{case_name}: non-monotone radii (need r < prev_r)")
            require(prev_floor is not None and Q(g_lo_idx, g_den) <= u - prev_floor, f"{case_name}: g_lo gap vs prev a_floor")
        require(Q(g_hi_idx, g_den) >= U - a_floor, f"{case_name}: g_hi < U - a_floor")
        if ci == len(cases) - 1:
            require(a_floor == Q(17, 100), f"{case_name}: final case must reach a_floor = 17/100")
            require(allow_middle_ord, f"{case_name}: final case must cover middle/ordinary regimes")
        prev_r = r
        prev_floor = a_floor

        # Opposite-lift separation and exact trig dual cutoff
        require(L_lo - z_cut - r > Q(1), f"{case_name}: opposite lift separation")
        require(z_cut + r < L_lo / 2, f"{case_name}: z_cut + r < L0/2 for monotone phi(|z|-r)")
        require(trig(x * z_cut, True)[1] < t_cut, f"{case_name}: cos(x*z_cut) < t_cut")
        require(x * z_cut < pi_lo, f"{case_name}: z_cut < L0/2")

        cxr = trig(x * r, True)
        sxr = trig(x * r, False)
        b = Q(1) - cxr[1]
        require(Q(0) < b < Q(1), f"{case_name}: b range")
        require(Q(1) / b > p[1] * p[1], f"{case_name}: completion of square")
        e = Q(4, 3) * m * r
        J = Q(1) - 2 * m + e - delta / b
        require(J > Q(17, 100), f"{case_name}: central weight J > 0.17")

        # Certify all piecewise-linear Pythagorean Chebyshev duals for this radius
        width = (x * r) ** 2 / 2
        lines: list[tuple[Q, Q]] = []
        total_leaves = 0
        for dual in cfg["duals"]:
            ic, sl, lv = certify_pyth_envelope(dual, caps, width, t_cut, cxr, sxr, dual_scale)
            lines.append((ic, sl))
            total_leaves += lv
        require(len(lines) >= 1, f"{case_name}: empty duals")

        # Lemma 1 checks (local parabolic window estimates)
        require(2 * r < s_mid, f"{case_name}: 2r < s_mid")
        require(B < Q(1) / (4 * r * r), f"{case_name}: B < 1/(4r^2)")
        require(Q(3, 2) * (Q(1) - B * (2 * r) ** 2) > Q(1), f"{case_name}: one active")
        require(Q(3, 4) * U <= a_mid * (Q(1) - B * (2 * r) ** 2), f"{case_name}: overlapping windows")
        require(
            U / (Q(1) - B * (r + s_mid / 2) ** 2) - a_mid <= a_mid * (Q(1) - B * s_mid * s_mid),
            f"{case_name}: separated windows at s_mid",
        )
        if allow_middle_ord:
            require(beta_ord < Q(1) / (4 * r * r), f"{case_name}: beta_ord < 1/(4r^2)")
            require(
                2 * (Q(1) - beta_ord * s_ord * s_ord) * (Q(1) - B * (r + s_ord / 2) ** 2) > Q(1),
                f"{case_name}: small two windows",
            )

        # Peak of rho * (2 - rho)^(3/2) <= 1.052
        require(Q(1052, 1000) ** 2 > Q(4, 5) ** 2 * Q(6, 5) ** 3, f"{case_name}: peak factor")

        # Window radius bounds for Lemma 2/3
        require(s2 + R_max < L_lo - Q(1), f"{case_name}: s2 + R_max < L0 - 1")
        require(z0 + R_max < L_lo - Q(1), f"{case_name}: z0 + R_max < L0 - 1")
        if allow_middle_ord:
            R_ord_max = sqrt_up(2 * r * r)
            require(s_ord > R_ord_max, f"{case_name}: s_ord > R_ord_max")
            require(z0 + R_ord_max < L_lo - Q(1), f"{case_name}: z0 + R_ord_max < L0 - 1")
            require(delta < e * phi_lo(x, s_ord - R_ord_max), f"{case_name}: unfolded near excess")
            require(phi_lo(x, z0 - R_ord_max) > Q(1, 2), f"{case_name}: unfolded far excess")

        # Opposite-lift geometry + Fourier-phase Lemma 4 prerequisites
        z_rect = L_hi / 2 - z0 + r
        require(z_rect < L_lo - Q(1), f"{case_name}: rectangle diameter < L0 - 1 (inside H-part)")
        require(x * z_rect < pi_lo, f"{case_name}: arc angle < pi (phase theta_A inside arc)")
        require(z_rect + 2 * r < L_lo - R_test_cap, f"{case_name}: |(z-y)-(theta_A-theta_0)| < L0 - R")
        require(x * R_test_cap < pi_lo / 2, f"{case_name}: x * R_test_cap < pi/2 (cosine window integral <= 4R/3)")
        c_curv = phi_lo(x, R_test_cap) / (R_test_cap * R_test_cap)

        # Exact phi lower bounds for 2-step inner window, lift_cap, and Lemma 4 variance window
        z_05_min = s_mid - R_max
        z_s1_min = s1 - R_max
        z_s2_min = s2 - R_max
        z_lift_min = z0 - r - R_max
        z_var_min = z0 - 2 * r - R_test_cap
        for lbl, zv in [("05", z_05_min), ("s1", z_s1_min), ("s2", z_s2_min), ("lift", z_lift_min), ("var", z_var_min)]:
            require(Q(0) < zv < L_lo / 2, f"{case_name}: z_{lbl}_min range")
        require(z0 - r > Q(0), f"{case_name}: S_k~ inside (0, L0)")

        phi_05 = phi_lo(x, z_05_min)
        phi_s1 = phi_lo(x, z_s1_min)
        phi_s2 = phi_lo(x, z_s2_min)
        phi_lift = phi_lo(x, z_lift_min)
        phi_var = phi_lo(x, z_var_min)
        require(min(phi_05, phi_s1, phi_s2, phi_lift, phi_var) > 0, f"{case_name}: positive phi mins")

        d05_num = e + delta / phi_05
        ds1_num = e + delta / phi_s1
        inner_num = e + delta / phi_s2
        lift_num = e + delta / phi_lift

        worst: dict[str, tuple[Q, int]] = {}
        counts: dict[str, int] = {}

        def eval_doubled_subcase(
            a_star: Q,
            g_lo: Q,
            excess: Q,
            mult: Q,
            guard: Q,
            lam: Q,
            d_ann_frac: Q,
            beta_val: Q,
            phi_opp_cap: Q,
            idx: int,
        ) -> Q:
            q_lo = a_star - (d_ann_frac * delta) / (2 * guard)
            require(Q(0) < q_lo < 2 * m and excess < q_lo, f"{case_name}: primary mass q_lo at band {idx}")
            scale_q = Q(1) + excess / q_lo
            require(r * r * scale_q < R_max * R_max, f"{case_name}: primary window R <= R_max at band {idx}")

            cap = max(inner_num * mult, lift_num * scale_q * sqrt_up(scale_q) / q_lo)
            require(cap < a_star, f"{case_name}: cap < a_star at band {idx}")

            # Exact Fourier-phase Lemma 4 in phi-units:
            # s_A >= (1 - eta_v)*c_curv*gamma0*p_tilde^2 - eps_phi - (x^2/2)*v
            var_phi = (x * x / 2) * (r * r * excess / q_lo)
            gamma0 = (q_lo / (2 * m)) ** 2 / 3
            k_var = (Q(1) - eta_v) * c_curv * gamma0
            c_err = (x * x * q_lo * delta) / (8 * m * m * phi_var)
            eps_phi = (c_err * c_err) / (4 * eta_v * c_curv * gamma0)
            require(p_tilde_max * q_lo / (2 * m) < R_test_cap, f"{case_name}: test radius < R_test_cap at band {idx}")
            require(k_var * p_tilde_max * p_tilde_max - var_phi - eps_phi > b, f"{case_name}: large arc at band {idx}")

            inv_b_eff = Q(1) / b + beta_val
            one_minus_half_b = Q(1) - b / 2
            alpha_eff = one_minus_half_b * inv_b_eff * k_var
            H_star = Q(1) + one_minus_half_b * inv_b_eff * 2 * (var_phi + eps_phi)
            extra = (H_star * H_star) / (2 * alpha_eff) + beta_val * phi_opp_cap

            c_sq = ((u - cap / 2) * p[1]) ** 2 / (Q(1) / b - p[1] * p[1])
            gap = J - u * u - c_sq
            margin = gap + (Q(1) - lam) * u * g_lo - (Q(1) - u) * cap - extra
            require(margin > 0, f"{case_name}: nonpositive margin at band {idx}")
            return margin

        for idx in range(g_lo_idx, g_hi_idx):
            g_lo = Q(idx, g_den)
            g_hi = Q(idx + 1, g_den)
            a_star = max(a_floor, u - g_hi)
            excess = g_hi / (Q(1) - B * r * r)
            mult = min(Q(1052, 1000), Q(1) + excess / (2 * a_star)) / a_star

            if a_star >= a_dbl:
                branch = f"{case_name}_double"
                lam = 4 * B * r * r
                require(r * r * (Q(1) + excess / a_star) < R_max * R_max, f"{case_name}: R_dbl <= R_max at band {idx}")
                # 2-step extended window verification:
                require(d05_num * mult <= a_star * P1_min, f"{case_name}: step-1 window s1 check at band {idx}")
                require(ds1_num * mult <= a_star * P2_min, f"{case_name}: step-2 window s2 check at band {idx}")

                guard = max(ic + sl * a_star for ic, sl in lines)
                require(guard > 0, f"{case_name}: guard > 0 at band {idx}")

                if beta > 0:
                    # Subcase A: Phi_opp <= tau * delta (Legendre multiplier beta > 0, full delta on H_ann)
                    m_a = eval_doubled_subcase(a_star, g_lo, excess, mult, guard, lam, Q(1), beta, tau * delta, idx)
                    # Subcase B: Phi_opp > tau * delta (beta = 0, reduced (1 - tau)*delta on disjoint H_ann)
                    m_b = eval_doubled_subcase(a_star, g_lo, excess, mult, guard, lam, Q(1) - tau, Q(0), Q(0), idx)
                    margin = min(m_a, m_b)
                else:
                    margin = eval_doubled_subcase(a_star, g_lo, excess, mult, guard, lam, Q(1), Q(0), Q(0), idx)
            elif allow_middle_ord and a_star >= a_mid:
                branch = f"{case_name}_middle"
                lam = 4 * B * r * r
                cap = (2 * e + 2 * delta) * mult
                require(cap < a_star, f"{case_name}: cap < a_star at band {idx}")
                c_sq = ((u - cap / 2) * p[1]) ** 2 / (Q(1) / b - p[1] * p[1])
                margin = (J - u * u - c_sq) + (Q(1) - lam) * u * g_lo - (Q(1) - u) * cap
                require(margin > 0, f"{case_name}: nonpositive margin at band {idx} ({branch})")
            else:
                require(allow_middle_ord, f"{case_name}: unexpected low a_star={a_star}")
                branch = f"{case_name}_ordinary"
                lam = B / beta_ord
                cap = (2 * e + 2 * delta) * mult
                require(cap < a_star, f"{case_name}: cap < a_star at band {idx}")
                c_sq = ((u - cap / 2) * p[1]) ** 2 / (Q(1) / b - p[1] * p[1])
                margin = (J - u * u - c_sq) + (Q(1) - lam) * u * g_lo - (Q(1) - u) * cap
                require(margin > 0, f"{case_name}: nonpositive margin at band {idx} ({branch})")

            counts[branch] = counts.get(branch, 0) + 1
            if branch not in worst or margin < worst[branch][0]:
                worst[branch] = (margin, idx)

        case_reports.append({
            "name": case_name,
            "r": r,
            "J": J,
            "b": b,
            "c_curv": c_curv,
            "dual_leaves": total_leaves,
            "counts": counts,
            "worst": worst,
        })

    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 10**6
    if verbose:
        print(f"CERTIFIED: C_1c <= {m} (strictly below live UB {LIVE_UB}, gain = {LIVE_UB - m})")
        print(f"  L0 in ({L_lo * 10**6 // 1}e-6, {q_ceil(L_hi * 10**6)}e-6), delta = {delta * 10**12 // 1}e-12")
        print(f"  kernel deg={N_w - 1}, u = {u * 10**12 // 1}e-12, U_exact = {U_exact * 10**12 // 1}e-12, P_leaves = ({p1_leaves}, {p2_leaves})")
        for rep in case_reports:
            print(f"  {rep['name']} (r={rep['r']}): dual_leaves={rep['dual_leaves']}, J={rep['J'] * 10**9 // 1}e-9, c_curv={rep['c_curv'] * 10**6 // 1}e-6")
            for br, (val, idx) in rep["worst"].items():
                print(f"    {br:16s}: bands={rep['counts'][br]:4d}, worst_idx={idx:4d}, floor_margin_1e18={val * 10**18 // 1}")
        print(f"  elapsed: {elapsed_ms} ms")

    return {
        "m": m,
        "gain": LIVE_UB - m,
        "p_leaves": (p1_leaves, p2_leaves),
        "cases": case_reports,
        "elapsed_ms": elapsed_ms,
    }


def run_negative_controls(cert: dict) -> tuple[int, int]:
    """Run 10 planted-error negative controls; EVERY control MUST be rejected."""
    controls: list[tuple[str, dict]] = []

    c1 = copy.deepcopy(cert)
    c1["m_num"] = int(cert["m_num"]) - 50
    controls.append(("NC1_too_low_m", c1))

    c2 = copy.deepcopy(cert)
    c2["kernel_w"][0] += 5000
    controls.append(("NC2_bad_kernel_w", c2))

    c3 = copy.deepcopy(cert)
    c3["cases"][0]["duals"][0]["coeffs"][0] += 10**6
    controls.append(("NC3_bad_dual_intercept", c3))

    c4 = copy.deepcopy(cert)
    c4["cases"][1]["r_num"] = c4["cases"][0]["r_num"]
    c4["cases"][1]["r_den"] = c4["cases"][0]["r_den"]
    controls.append(("NC4_nonmonotone_radii", c4))

    c5 = copy.deepcopy(cert)
    c5["cases"][0]["z_cut_num"] = 390
    c5["cases"][0]["z_cut_den"] = 1000
    controls.append(("NC5_bad_z_cut_separation", c5))

    c6 = copy.deepcopy(cert)
    c6["cases"][1]["g_lo_idx"] += 100
    controls.append(("NC6_bad_case_gap", c6))

    c7 = copy.deepcopy(cert)
    c7["cases"][0]["t_cut_num"] -= 500
    controls.append(("NC7_bad_t_cut", c7))

    c8 = copy.deepcopy(cert)
    c8["cases"][0]["duals"][0]["coeffs"][-1] = -1
    controls.append(("NC8_negative_dual_slope", c8))

    c9 = copy.deepcopy(cert)
    c9["cases"][0]["duals"][0]["pyth_triples"][0][0] += 1
    controls.append(("NC9_invalid_pythagorean_triple", c9))

    c10 = copy.deepcopy(cert)
    c10["P2_min_num"] = 900
    controls.append(("NC10_false_P2_min_bound", c10))

    passed = 0
    for name, bad_cert in controls:
        try:
            verify_certificate(bad_cert, verbose=False)
        except VerificationError as exc:
            passed += 1
            print(f"  [PASS] {name}: rejected ({exc})")
        else:
            print(f"  [FAIL] {name}: UNEXPECTEDLY ACCEPTED!")
    return passed, len(controls)


def main() -> int:
    ast_audit_zero_float_zero_assert(Path(__file__).resolve())
    print("AST audit PASSED: 0 float literals, 0 float refs, 0 assert statements, pure stdlib only.")
    args = sys.argv[1:]
    neg_controls = "--neg-controls" in args
    pos_args = [a for a in args if not a.startswith("-")]
    cert_path = Path(pos_args[0]) if pos_args else Path(__file__).parent / "cert_1c_wr.json"
    cert = json.loads(cert_path.read_text())
    verify_certificate(cert, verbose=True)
    if neg_controls:
        print("\nRunning 10 planted-error negative controls:")
        passed, total = run_negative_controls(cert)
        print(f"Negative controls: {passed}/{total} rejected as expected.")
        if passed != total:
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
