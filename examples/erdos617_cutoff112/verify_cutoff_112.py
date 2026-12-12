"""100% Exact Rational Certificate for R <= 2^112 (Erdos Problem #617 / Constant 101a).
Zero floating-point numbers are used in any assertion; every check is exact Fraction / int arithmetic.
"""
from fractions import Fraction as F

# ==============================================================================
# GLOBAL PARAMETERS
# ==============================================================================
EXP = 112
K = 400
H = 21
B_MAX = 128                  # Qualification: b_i <= r / 128 (at most U_FAIL = 63 fail)
U_FAIL = 63                  # Since sum (b_i)_+ <= r/2, at most 63 parts have b_i > r/128
TAU = F(497, 1000)           # Single-pass pruning threshold: d_J(v, foreign) > TAU * r
L_CIRC = F(555, 1000)        # Excess-arc circle circumference: L_CIRC * r
FILL = F(394, 1000)          # Baseline load budget: FILL = s * rho
C_SHORT = F(151, 1000)       # Exterior shortage: Delta = h*r - |G| > C_SHORT * r
RM_INT = 32                  # Unique-strong retry probability: RM_INT * rho
N_GRID = 512                 # Discrete geometric grid ratio q = (N_GRID + 1) / N_GRID = 513/512
Q_GRID = F(N_GRID + 1, N_GRID)
I_EPS = F(1, 2**24)          # Global small error cap: 1/r, h^2/r, 1/(R*K^2) < I_EPS
Q0_PRICE = F(1, 10000)       # Rounding cushion in one-clique arrival pricing

# Shortage constants (decoupled tau_a = 28/100, tau_rep = 18/100)
TAU_A = F(28, 100)
TAU_REP = F(18, 100)
THETA_A = F(405, 1000)
THETA_O = F(273, 1000)
PRICE_A = F(58, 100)
PRICE_O = F(90, 100)
TRIM_DEG = F(13, 200)        # 0.065

# Two bands for Y* = 2 - TAU * t in [1, 2]:
# (name, y_lo, y_hi, R, S, alpha, beta)
BANDS = [
    ("Band1", F(1), F(6, 5), 2**13, 28215801, F(209, 1000), F(291, 1000)),
    ("Band2", F(6, 5), F(2), 2**14, 23726566, F(207, 1000), F(289, 1000)),
]

# 14 width cells covering [0, 1] in units of 1/128
PTS = [0, 32, 48, 56, 62, 64, 66, 72, 80, 96, 112, 120, 124, 126, 128]
CELLS = [(F(PTS[i], 128), F(PTS[i + 1], 128)) for i in range(len(PTS) - 1)]

# ==============================================================================
# 1. VERIFY GLOBAL SHORTAGE (EXACT FRACTIONS)
# ==============================================================================
def verify_shortage():
    A_max = max(b[5] for b in BANDS)
    X_max = 2 * max(b[6] for b in BANDS)
    h_min = K - 1
    b_cap = F(1, B_MAX)
    xi = C_SHORT * C_SHORT + I_EPS
    moment = (1 + F(1, h_min)) * C_SHORT * C_SHORT + 3 * I_EPS
    raw = C_SHORT + xi / (2 * (1 - I_EPS))

    # Ordinary temporary trimming (with qualification b_i <= r / 128)
    ORD_DEF = (X_max + A_max / TRIM_DEG) / K
    ORD_DEG = TRIM_DEG + X_max / K + b_cap

    def def_a(j):
        if j == 0: return F(0)
        s = min(raw, j * TAU_A / 2)
        return s + (moment - s * s / j) / TAU_A

    D1 = def_a(1)
    s1_rep = min(raw, TAU_REP / 2)
    D1_rep = s1_rep + (moment - s1_rep * s1_rep) / TAU_REP

    def check_aux_prod(w, loss):
        assert w - loss > D1, (w, loss, float(D1))
        a1 = max(F(0), min(min(raw, loss), w / 2))
        min_val = w * (w - loss) - w * a1 + a1 * a1
        if raw > loss:
            a2 = max(loss, min(raw, (w - loss / 2) * F(2, 3)))
            v2 = w * (w - loss) - loss * loss / 4 - (w - loss / 2) * a2 + F(3, 4) * a2 * a2
            if v2 < min_val: min_val = v2
        assert min_val > moment, (float(min_val), float(moment))

    check_aux_prod(F(1), 2 * TAU_A)
    check_aux_prod(1 - 2 * THETA_A, F(0))
    check_aux_prod(1 - THETA_A, TAU_A)  # 1-ext + 1-rep (for unique-large completeness on all of A_i)
    assert 1 - ORD_DEF - 2 * THETA_O - FILL > F(1, H)

    for th, cap, pr in ((THETA_O, ORD_DEF, PRICE_O), (THETA_A, D1, PRICE_A)):
        a = pr * cap + Q0_PRICE
        assert th - a > 0 and 2 * (cap + a) < 1 and 2 * (th - a) * (1 + pr) > 1
        assert 2 * (th - a) * Q0_PRICE > (th + cap + F(1, 2)) * I_EPS

    for j in (0, 1, 2):
        check_aux_prod(1 - THETA_A, j * TAU_REP + (2 - j) * ORD_DEG)
        assert 1 - ORD_DEF - THETA_O - FILL - (2 - j) * ORD_DEG > F(1, H)

    types_list = ((THETA_O, ORD_DEF, ORD_DEF), (THETA_A, D1, D1_rep))
    for left in (0, 1):
        for right in (0, 1):
            j = left + right
            th, d1_cut, d1_list = types_list[left]
            d2_cut, d2_list = types_list[right][1], types_list[right][2]
            cost_sum = PRICE_A * def_a(j) + PRICE_O * (2 - j) * ORD_DEF + 2 * Q0_PRICE
            total_cut = def_a(j) + (2 - j) * ORD_DEF
            bound = min(d1_cut * d2_cut, total_cut * total_cut / 4)
            if j == 2: bound = min(bound, xi)
            fac = th - d2_list - cost_sum
            assert fac > 0 and 1 - d1_list - th > 0
            assert (1 - d1_list - th) * fac > bound + I_EPS, (left, right)

    # m = 3: explicit rational lam3 for j = 0, 1, 2; direct for j = 3!
    lam3_map = {0: F(17, 1000), 1: F(55, 1000), 2: F(110, 1000)}
    for j in range(4):
        cost_sum = PRICE_A * def_a(j) + PRICE_O * (3 - j) * ORD_DEF + 3 * Q0_PRICE
        direct = j * THETA_A + (3 - j) * THETA_O - cost_sum
        if j == 3:
            assert direct > 1, float(direct)
        else:
            check_aux_prod(1 - THETA_A, j * TAU_REP + (3 - j) * ORD_DEG)
            assert 1 - ORD_DEF - THETA_O - FILL - (3 - j) * ORD_DEG > F(1, H)
            Dj = def_a(j)
            e_aa = min(xi, F(j - 1, 2 * j) * Dj * Dj) if j >= 2 else F(0)
            e_ao = (3 - j) * Dj * ORD_DEF
            e_oo = F((3 - j) * (2 - j), 2) * ORD_DEF * ORD_DEF
            edge_sum = e_aa + e_ao + e_oo + 3 * I_EPS
            lam3 = lam3_map[j]
            assert lam3 * lam3 > edge_sum, (j, float(lam3**2), float(edge_sum))
            gains = []
            if j > 0: gains.append((1 - D1_rep - lam3) - THETA_A)
            if j < 3: gains.append((1 - ORD_DEF - lam3) - THETA_O)
            assert direct + min(gains) > 1, (j, float(direct + min(gains)))

    # m = 4: direct for all j = 0..4 (hence all m >= 4 since each marginal contribution > 0!)
    for j in range(5):
        cost_sum = PRICE_A * def_a(j) + PRICE_O * (4 - j) * ORD_DEF + 4 * Q0_PRICE
        assert j * THETA_A + (4 - j) * THETA_O - cost_sum > 1, (j,)

    print(f"[OK] Shortage verified! D1={float(D1):.5f}, D1_rep={float(D1_rep):.5f}, ORD_DEF={float(ORD_DEF):.5f}, ORD_DEG={float(ORD_DEG):.5f}")

# ==============================================================================
# 2. VERIFY DISCRETE GEOMETRIC GRID WIDTH BOUND AT N = 512 (ZERO LOG!)
# ==============================================================================
def verify_discrete_width():
    lam0 = F(K - U_FAIL - 1, K)  # 336/400 = 21/25 = 0.84
    J_vals = [0, 88, 188, 280, 355, 438, 525, 600, 650, 688, 710, 738, 775, 825, 900, 1025]
    J_mid = 355
    L_save = F(558, 1000)  # 0.558
    min_save = F(10)
    for idx in range(len(J_vals)):
        Jk = J_vals[idx]
        qJ = Q_GRID ** Jk
        u_lo = F(1) / (Q_GRID ** J_vals[idx + 1]) if idx + 1 < len(J_vals) else F(0)
        qmid = Q_GRID ** J_mid
        A_lo = (F(1) / qmid) * (1 - F(1) / qmid) if Jk >= J_mid else (F(1) / qJ) * (1 - F(1) / qJ)
        if Jk == 0:
            save = lam0 * u_lo
        else:
            save = lam0 * u_lo + A_lo * qJ + F(1) / Q_GRID - F(1) / (qJ * Q_GRID) - F(Jk, N_GRID + 1)
        assert save > L_save, (idx, Jk, float(save))
        if save < min_save: min_save = save
    print(f"[OK] Discrete L_save verified at N={N_GRID}: min_save = {float(min_save):.5f} > {float(L_save)}")

    d_gap = 1 - 2 * TAU
    for name, y_lo, y_hi, R, S, alpha, beta in BANDS:
        assert 2 * (1 - I_EPS) * beta >= alpha
        assert TAU * beta <= alpha
        assert K * d_gap / (2 * beta) - 1 >= lam0
        assert S**4 * R <= 2**EXP
        assert F(1, R * K * K) < I_EPS
        c_max = max(y_lo / alpha + ((2 - y_lo) / TAU) / beta,
                    y_hi / alpha + ((2 - y_hi) / TAU) / beta)
        M = int((N_GRID + 1) * (c_max - L_save)) + 2
        assert F(M - 1, N_GRID + 1) > c_max - L_save
        assert (N_GRID + 1) ** M * K <= (N_GRID ** M) * S
        # Also verify fast repeated-squaring upper bound for Lean kernel!
        # (513/512)^512 <= 2716/1000, and (513/512)^M <= (2716/1000)^(M//512) * (513/512)^(M%512)
        assert Q_GRID ** 512 <= F(2716, 1000)
        q_upper = F(2716, 1000) ** (M // 512) * (Q_GRID ** (M % 512))
        assert q_upper * K <= S, (name, float(q_upper * K), S)
        print(f"[OK] {name} width verified! M={M}, S={S}, S^4*R<=2^{EXP}, fast_upper*K={float(q_upper*K):.1f} <= {S}!")

# ==============================================================================
# 3. VERIFY ALL 14 CELLS FOR BOTH BANDS (EXACT FRACTIONS)
# ==============================================================================
def verify_all_cells():
    r_arc = F(1) / L_CIRC
    q_min = L_CIRC - TAU
    M_prod = min(q_min * TAU, F(1, 2) * (L_CIRC - F(1, 2)))
    rho = FILL / K
    b_cap = F(1, B_MAX)
    k_over = F(1025, 1024)
    over_mult = 2 * k_over * k_over
    assert RM_INT * rho < 1

    for name, y_lo, y_hi, R, S, alpha, beta in BANDS:
        eta = F(1) / (R * FILL * FILL)
        assert 4 * H * H * alpha < K
        assert 1 - 2 * beta / K - FILL - L_CIRC > F(1, H)
        chosen_a = []
        min_m = F(1)
        for wl, wr in CELLS:
            peak = max(wl, min(F(1, 2), wr))
            A, X, B = alpha * wr, 2 * beta * wr, 4 * beta * beta * peak * (1 - peak)
            gamma, g, kappa = A / FILL, X / FILL, B / FILL
            x = g * rho
            j = (1 + RM_INT * rho) / (1 - x)
            sc = F(RM_INT, 2) * (1 - rho) - 1 - g
            assert sc > 1
            assert 2 * x / (q_min * q_min) + 2 * I_EPS / q_min < 1
            if F(9, 4) * x / (q_min * q_min) + 3 * I_EPS / q_min < 1:
                z_factor = 1 + F(9, 8) * x / (q_min * q_min) + F(3, 4) * I_EPS / q_min
            else:
                z_factor = 1 + 2 * x / (q_min * q_min) + I_EPS / q_min
            bad_rep = (j / M_prod) * z_factor * (3 * I_EPS / FILL + g * kappa * rho)
            ncap = (1 + 2 * j * x) * gamma + b_cap + x
            best_m = F(-1)
            best_a = None
            a_hi_f = min(float(2 / kappa) if kappa > 0 else 10.0, float(F(999, 1000) / ncap))
            for ai in range(int(float(r_arc) * 200) + 1, min(1000, int(a_hi_f * 200)) + 1):
                a = F(ai, 200)
                if a <= r_arc or a * kappa >= 2: continue
                k = r_arc / (a - r_arc)
                b_coef = j * (1 + 1 / k)
                if a * ncap + 2 * b_coef * x >= 1: continue
                V = a * ((1 + 2 * j * x) * y_hi / FILL + F(4, K)) + F(6, K) * b_coef
                mc = k * eta * (((1 + V) ** 2 + V / K) / 2 + F(1, 2 * K))
                def rep(W, l): return k * (b_coef * W + l) ** 2 / (2 - a * kappa) + mc
                z1 = over_mult * rep(2 * kappa, F(0)) + 2 * eta
                lam = F(1, 2) + 2 * x / (1 - x)
                eff = lam * kappa + bad_rep
                W = kappa / (1 - x) + g * (eff + z1 * rho) / sc
                z2 = over_mult * rep(W, F(0)) + 2 * eta
                if max(z1, z2) * rho * rho >= min(C_SHORT / 1024, F(1, 16)): continue
                if C_SHORT - eff * rho <= 0: continue
                eps0 = rep(W, F(0)) + eta * (F(1, 2) + F(1, 2 * K))
                eps1 = rep(W, eff) + g * eff + eff * eff / 2 + eta * (F(1, 2) + F(1, 2 * K))
                if eps0 >= 1 or eps1 >= 1: continue
                m0 = (1 - eps0) * (C_SHORT - eff * rho) - eff - z2 * rho - F(1, FILL * R * K * K)
                m1 = (1 - eps1) * (C_SHORT - eff * rho) - z2 * rho - F(1, FILL * R * K * K)
                m = min(m0, m1)
                if m > best_m:
                    best_m = m; best_a = a
            assert best_m > 0, (name, wl, wr, float(best_m))
            if best_m < min_m: min_m = best_m
            chosen_a.append((int(wl * 128), int(wr * 128), str(best_a), round(float(best_m), 6)))
        print(f"[OK] {name} all {len(CELLS)} cells verified! min_margin = {float(min_m):.6f}")
        print("     cell a-table:", [(l, r, a) for l, r, a, _ in chosen_a])

if __name__ == "__main__":
    verify_shortage()
    verify_discrete_width()
    verify_all_cells()
    print(f"\nALL CHECKS PASSED IN 100% EXACT RATIONAL ARITHMETIC FOR r >= 2^{EXP}!!")
