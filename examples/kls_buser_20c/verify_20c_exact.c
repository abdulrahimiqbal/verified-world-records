/*
 * verify_20c_exact.c — Standalone zero-float C11 exact verifier for Constant 20c
 * (Sharp Cheeger-Buser Transfer for Log-Concave / RCD(0, infty) Measures).
 *
 * Compile: clang -O2 -Wall -Wextra -Werror -std=c11 verify_20c_exact.c -o verify_20c_exact
 * ZERO <math.h>, ZERO float, ZERO double!
 * Uses unsigned __int128 + exact 256-bit cross-multiplication for all checks.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

static const u128 SCALE = (u128)1000000000000ULL; /* 10^12 */

typedef struct {
    u128 num;
    u128 den;
} Rat;

typedef struct {
    Rat s;
    Rat c;
    u128 inv_sqrt_s_ub_fp;
} Atom;

#define MAX_ATOMS 16
#define MAX_GRID  512

typedef struct {
    u128 scale;
    Rat pi_lb;
    Rat w0;
    Rat a;
    u128 sqrt_a_ub_fp;
    int n_atoms;
    Atom atoms[MAX_ATOMS];
    u128 U_max;
    int n_grid;
    Rat grid[MAX_GRID];
    u128 claimed_I_ub_fp;
    Rat claimed_C_buser;
    Rat claimed_BK;
    Rat claimed_KLS14;
    Rat claimed_thm1_C;
    Rat claimed_thm1_BK;
    Rat claimed_thm1_KLS14;
    Rat C_P_BK;
    Rat C_P_KLS14;
} Cert;

/* Exact 256-bit unsigned integer (4 x 64-bit little-endian limbs) */
typedef struct {
    uint64_t w[4];
} u256;

static u256 u256_mul128(u128 a, u128 b) {
    uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
    u128 p00 = (u128)a0 * b0;
    u128 p01 = (u128)a0 * b1;
    u128 p10 = (u128)a1 * b0;
    u128 p11 = (u128)a1 * b1;

    u256 r;
    r.w[0] = (uint64_t)p00;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    r.w[1] = (uint64_t)mid;
    u128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
    r.w[2] = (uint64_t)hi;
    r.w[3] = (uint64_t)((hi >> 64) + (p11 >> 64));
    return r;
}

/* Exact comparison: returns -1 if a*b < c*d, 0 if equal, +1 if a*b > c*d */
static int cmp_mul128(u128 a, u128 b, u128 c, u128 d) {
    u256 L = u256_mul128(a, b);
    u256 R = u256_mul128(c, d);
    for (int i = 3; i >= 0; i--) {
        if (L.w[i] < R.w[i]) return -1;
        if (L.w[i] > R.w[i]) return 1;
    }
    return 0;
}

static u128 gcd128(u128 a, u128 b) {
    while (b != 0) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u128 ceil_div(u128 a, u128 b) {
    if (b == 0) {
        fprintf(stderr, "FATAL: division by zero\n");
        exit(2);
    }
    return (a == 0) ? 0 : (1 + (a - 1) / b);
}

static u128 safe_mul(u128 a, u128 b) {
    if (a != 0 && b > ((~(u128)0) / a)) {
        fprintf(stderr, "FATAL: u128 multiplication overflow\n");
        exit(2);
    }
    return a * b;
}

static Rat rat_norm(u128 n, u128 d) {
    if (d == 0) {
        fprintf(stderr, "FATAL: zero denominator\n");
        exit(2);
    }
    u128 g = gcd128(n, d);
    Rat r = { n / g, d / g };
    return r;
}

static Rat rat_mul(Rat x, Rat y) {
    u128 g1 = gcd128(x.num, y.den);
    u128 g2 = gcd128(y.num, x.den);
    return rat_norm(safe_mul(x.num / g1, y.num / g2), safe_mul(x.den / g2, y.den / g1));
}

static Rat rat_sub(Rat x, Rat y) {
    /* Requires x >= y */
    u128 g = gcd128(x.den, y.den);
    u128 lhs = safe_mul(x.num, y.den / g);
    u128 rhs = safe_mul(y.num, x.den / g);
    if (lhs < rhs) {
        fprintf(stderr, "FATAL: negative rat_sub\n");
        exit(2);
    }
    return rat_norm(lhs - rhs, safe_mul(x.den / g, y.den));
}

static int rat_lt(Rat x, Rat y) {
    return cmp_mul128(x.num, y.den, y.num, x.den) < 0;
}

static int rat_gt_int(Rat x, u128 k) {
    return cmp_mul128(x.num, 1, k, x.den) > 0;
}

static u128 rat_fp_lo(Rat x) {
    u128 g = gcd128(SCALE, x.den);
    return safe_mul(x.num, SCALE / g) / (x.den / g);
}

static u128 rat_fp_hi(Rat x) {
    u128 g = gcd128(SCALE, x.den);
    return ceil_div(safe_mul(x.num, SCALE / g), x.den / g);
}

/* Exact Machin pi lower/upper bounds at fixed-point scale P = 10^18 */
static int verify_pi_machin(Rat pi_lb, u128 *out_pi_lo_18, u128 *out_pi_hi_18) {
    const u128 P = (u128)1000000000000000000ULL; /* 10^18 */
    /* arctan(1/5): 2*m terms for lower bound, +1 term for upper bound, m=7 => k=0..14 (5^29 < 2e20) */
    u128 a5_lo = 0, a5_hi = 0;
    u128 p5 = 5;
    for (int k = 0; k < 14; k++) {
        u128 denom = (u128)(2 * k + 1) * p5;
        if (k % 2 == 0) {
            a5_lo += P / denom;          /* floor for positive term in LB */
            a5_hi += ceil_div(P, denom); /* ceil for positive term in UB */
        } else {
            a5_lo -= ceil_div(P, denom); /* ceil for subtracted term in LB */
            a5_hi -= P / denom;          /* floor for subtracted term in UB */
        }
        p5 *= 25;
    }
    /* k = 14 positive term added to UB only */
    a5_hi += ceil_div(P, (u128)29 * p5);

    /* arctan(1/239): m=3 => k=0..5 (239^11 < 1.5e26 << 3.4e38) */
    u128 a239_lo = 0, a239_hi = 0;
    u128 p239 = 239;
    for (int k = 0; k < 6; k++) {
        u128 denom = (u128)(2 * k + 1) * p239;
        if (k % 2 == 0) {
            a239_lo += P / denom;
            a239_hi += ceil_div(P, denom);
        } else {
            a239_lo -= ceil_div(P, denom);
            a239_hi -= P / denom;
        }
        if (k < 5) p239 *= (u128)(239 * 239);
    }
    p239 *= (u128)(239 * 239);
    a239_hi += ceil_div(P, (u128)13 * p239);

    u128 pi_lo_18 = 16 * a5_lo - 4 * a239_hi;
    u128 pi_hi_18 = 16 * a5_hi - 4 * a239_lo;
    *out_pi_lo_18 = pi_lo_18;
    *out_pi_hi_18 = pi_hi_18;
    /* Check pi_lb < pi_lo_18 / P */
    return cmp_mul128(pi_lb.num, P, pi_lo_18, pi_lb.den) < 0;
}

/* Sound fixed-point exp(-x) lower bound (S = 10^12) */
static u128 exp_neg_lb_fp(u128 x_hi_fp) {
    if (x_hi_fp == 0) return SCALE;
    if (x_hi_fp >= 28 * SCALE) return 0;
    int r = 0;
    u128 y = x_hi_fp;
    const u128 lim = SCALE / 8;
    while (y > lim) {
        y = ceil_div(y, 2);
        r++;
    }
    u128 p2_lo = (y * y) / SCALE;
    u128 p2_hi = ceil_div(y * y, SCALE);
    u128 p3_lo = (p2_lo * y) / SCALE;
    u128 p3_hi = ceil_div(p2_hi * y, SCALE);
    u128 p4_lo = (p3_lo * y) / SCALE;
    u128 p4_hi = ceil_div(p3_hi * y, SCALE);
    u128 p5_hi = ceil_div(p4_hi * y, SCALE);

    u128 pos = SCALE + (p2_lo / 2) + (p4_lo / 24);
    u128 neg = y + ceil_div(p3_hi, 6) + ceil_div(p5_hi, 120);
    u128 val = (pos > neg) ? (pos - neg) : 0;
    for (int i = 0; i < r; i++) {
        val = (val * val) / SCALE;
    }
    return val;
}

/* Sound fixed-point exp(-x) upper bound (S = 10^12) */
static u128 exp_neg_ub_fp(u128 x_lo_fp) {
    if (x_lo_fp == 0) return SCALE;
    int r = 0;
    u128 y = x_lo_fp;
    const u128 lim = SCALE / 8;
    while (y > lim) {
        y = y / 2;
        r++;
    }
    u128 p2_lo = (y * y) / SCALE;
    u128 p2_hi = ceil_div(y * y, SCALE);
    u128 p3_lo = (p2_lo * y) / SCALE;
    u128 p3_hi = ceil_div(p2_hi * y, SCALE);
    u128 p4_lo = (p3_lo * y) / SCALE;
    u128 p4_hi = ceil_div(p3_hi * y, SCALE);
    u128 p5_lo = (p4_lo * y) / SCALE;
    u128 p5_hi = ceil_div(p4_hi * y, SCALE);
    u128 p6_hi = ceil_div(p5_hi * y, SCALE);

    u128 pos = SCALE + ceil_div(p2_hi, 2) + ceil_div(p4_hi, 24) + ceil_div(p6_hi, 720);
    u128 neg = y + (p3_lo / 6) + (p5_lo / 120);
    u128 val = (pos > neg) ? (pos - neg) : 0;
    if (val > SCALE) val = SCALE;
    for (int i = 0; i < r; i++) {
        val = ceil_div(val * val, SCALE);
        if (val > SCALE) val = SCALE;
    }
    return val;
}

static u128 phi_point_lb_fp(Rat u, const Cert *C) {
    u128 e_au_ub = exp_neg_ub_fp(rat_fp_lo(rat_mul(C->a, u)));
    u128 total = safe_mul(C->w0.num, SCALE - e_au_ub) / C->w0.den;
    for (int k = 0; k < C->n_atoms; k++) {
        u128 e_su_lb = exp_neg_lb_fp(rat_fp_hi(rat_mul(C->atoms[k].s, u)));
        Rat cu = rat_mul(C->atoms[k].c, u);
        total += safe_mul(cu.num, e_su_lb) / cu.den;
    }
    return total;
}

static u128 phi_secant_lb_fp(Rat L, Rat R, const Cert *C) {
    u128 phiL = phi_point_lb_fp(L, C);
    u128 phiR = phi_point_lb_fp(R, C);
    u128 base = (phiL < phiR) ? phiL : phiR;

    Rat diff = rat_sub(R, L);
    Rat d2_8 = rat_mul(rat_mul(diff, diff), rat_norm(1, 8));
    u128 w2_8_fp = rat_fp_hi(d2_8);

    u128 curv_pen = 0;
    for (int k = 0; k < C->n_atoms; k++) {
        Rat sR = rat_mul(C->atoms[k].s, R);
        if (rat_gt_int(sR, 2)) {
            u128 cs_fp = rat_fp_hi(rat_mul(C->atoms[k].c, C->atoms[k].s));
            u128 sR_m2_fp = rat_fp_hi(rat_sub(sR, rat_norm(2, 1)));
            u128 e_sL_ub = exp_neg_ub_fp(rat_fp_lo(rat_mul(C->atoms[k].s, L)));
            u128 t1 = ceil_div(safe_mul(cs_fp, sR_m2_fp), SCALE);
            u128 t2 = ceil_div(safe_mul(t1, e_sL_ub), SCALE);
            u128 t3 = ceil_div(safe_mul(t2, w2_8_fp), SCALE);
            curv_pen += t3;
        }
    }
    return (base > curv_pen) ? (base - curv_pen) : 0;
}

/* Compare (I_ub_fp / SCALE)^2 * (cp.num / cp.den) < (bound.num / bound.den)^2 * (pi_lb.num / pi_lb.den) */
static int check_kls_sq_bound(u128 I_ub_fp, Rat cp, Rat bound, Rat pi_lb) {
    /* Reduce (I_ub_fp^2 * cp.num * bound.den^2 * pi_lb.den) < (SCALE^2 * cp.den * bound.num^2 * pi_lb.num) */
    Rat I_sq = rat_mul(rat_norm(I_ub_fp, SCALE), rat_norm(I_ub_fp, SCALE));
    Rat lhs = rat_mul(I_sq, cp);
    Rat rhs = rat_mul(rat_mul(bound, bound), pi_lb);
    return rat_lt(lhs, rhs);
}

static int verify_cert(const Cert *C, int verbose, const char **err_out) {
    if (C->scale != SCALE) { *err_out = "invalid scale"; return 0; }

    u128 pi_lo_18 = 0, pi_hi_18 = 0;
    if (!verify_pi_machin(C->pi_lb, &pi_lo_18, &pi_hi_18)) {
        *err_out = "Machin pi_lb check failed"; return 0;
    }

    if (!rat_gt_int(C->w0, 1) || C->a.num == 0 || C->sqrt_a_ub_fp == 0) {
        *err_out = "invalid w0/a/sqrt_a"; return 0;
    }
    /* Check sqrt_a_ub_fp^2 * a.den >= a.num * SCALE^2 */
    if (cmp_mul128(safe_mul(C->sqrt_a_ub_fp, C->sqrt_a_ub_fp), C->a.den,
                   C->a.num, safe_mul(SCALE, SCALE)) < 0) {
        *err_out = "sqrt_a_ub_fp^2 < a"; return 0;
    }

    u128 I_ub_fp = ceil_div(safe_mul(safe_mul(2, C->w0.num), C->sqrt_a_ub_fp), C->w0.den);
    for (int k = 0; k < C->n_atoms; k++) {
        if (C->atoms[k].s.num == 0 || C->atoms[k].c.num == 0 || C->atoms[k].inv_sqrt_s_ub_fp == 0) {
            *err_out = "invalid atom"; return 0;
        }
        /* Check inv_sqrt_s_ub_fp^2 * s.num >= s.den * SCALE^2 */
        u128 sq = safe_mul(C->atoms[k].inv_sqrt_s_ub_fp, C->atoms[k].inv_sqrt_s_ub_fp);
        if (cmp_mul128(sq, C->atoms[k].s.num, C->atoms[k].s.den, safe_mul(SCALE, SCALE)) < 0) {
            *err_out = "inv_sqrt_s_ub_fp^2 < 1/s_k"; return 0;
        }
        I_ub_fp += ceil_div(safe_mul(C->atoms[k].c.num, C->atoms[k].inv_sqrt_s_ub_fp), C->atoms[k].c.den);
    }
    if (I_ub_fp > C->claimed_I_ub_fp) {
        *err_out = "computed I_ub_fp exceeds claimed"; return 0;
    }

    /* Check grid contiguity */
    if (C->n_grid < 2 || C->U_max <= 1) { *err_out = "grid/U_max too small"; return 0; }
    if (C->grid[0].num != C->grid[0].den) { *err_out = "grid[0] != 1"; return 0; }
    if (cmp_mul128(C->grid[C->n_grid - 1].num, 1, C->U_max, C->grid[C->n_grid - 1].den) != 0) {
        *err_out = "grid[end] != U_max"; return 0;
    }
    for (int j = 0; j < C->n_grid - 1; j++) {
        if (!rat_lt(C->grid[j], C->grid[j + 1])) {
            *err_out = "grid not strictly increasing"; return 0;
        }
    }

    /* Tail check at U_max */
    u128 e_aU_ub = exp_neg_ub_fp(rat_fp_lo(rat_mul(C->a, rat_norm(C->U_max, 1))));
    u128 tail_lb_fp = safe_mul(C->w0.num, SCALE - e_aU_ub) / C->w0.den;
    if (tail_lb_fp < SCALE) {
        *err_out = "tail bound failed at U_max"; return 0;
    }

    /* All subintervals */
    u128 min_lb = ~(u128)0;
    int worst_j = -1;
    for (int j = 0; j < C->n_grid - 1; j++) {
        u128 lb = phi_secant_lb_fp(C->grid[j], C->grid[j + 1], C);
        if (lb < SCALE) {
            *err_out = "interval secant lower bound < 1"; return 0;
        }
        if (lb < min_lb) { min_lb = lb; worst_j = j; }
    }

    /* Check C_buser = I_ub^2 / pi_lb < claimed_C_buser */
    {
        Rat I_sq = rat_mul(rat_norm(I_ub_fp, SCALE), rat_norm(I_ub_fp, SCALE));
        Rat rhs = rat_mul(C->claimed_C_buser, C->pi_lb);
        if (!rat_lt(I_sq, rhs)) { *err_out = "C_buser >= claimed"; return 0; }
    }
    if (!check_kls_sq_bound(I_ub_fp, C->C_P_BK, C->claimed_BK, C->pi_lb)) {
        *err_out = "BK2026 bound failed"; return 0;
    }
    if (!check_kls_sq_bound(I_ub_fp, C->C_P_KLS14, C->claimed_KLS14, C->pi_lb)) {
        *err_out = "KLS14 bound failed"; return 0;
    }

    /* Theorem 1 (8 / pi) checks */
    {
        Rat eight = rat_norm(8, 1);
        if (!rat_lt(eight, rat_mul(C->claimed_thm1_C, C->pi_lb))) {
            *err_out = "Thm 1 8/pi bound failed"; return 0;
        }
        if (!rat_lt(rat_mul(eight, C->C_P_BK), rat_mul(rat_mul(C->claimed_thm1_BK, C->claimed_thm1_BK), C->pi_lb))) {
            *err_out = "Thm 1 BK2026 bound failed"; return 0;
        }
        if (!rat_lt(rat_mul(eight, C->C_P_KLS14), rat_mul(rat_mul(C->claimed_thm1_KLS14, C->claimed_thm1_KLS14), C->pi_lb))) {
            *err_out = "Thm 1 KLS14 bound failed"; return 0;
        }
    }

    if (verbose) {
        printf("PASS [Machin pi]:   pi_lo = %llu.%018llu > pi_lb\n",
               (unsigned long long)(pi_lo_18 / (u128)1000000000000000000ULL),
               (unsigned long long)(pi_lo_18 % (u128)1000000000000000000ULL));
        printf("PASS [Sqrt checks]: sqrt(a) and all %d inv_sqrt(s_k) verified in exact u128/u256\n", C->n_atoms);
        printf("PASS [Tail]:        u >= %llu: Phi_w(u) >= %llu / 10^12 >= 1\n",
               (unsigned long long)C->U_max, (unsigned long long)tail_lb_fp);
        printf("PASS [Intervals]:   all %d intervals on [1, %llu] certified! min LB = %llu / 10^12 (idx %d)\n",
               C->n_grid - 1, (unsigned long long)C->U_max, (unsigned long long)min_lb, worst_j);
        printf("PASS [Exact I_ub]:  %llu / 10^12\n", (unsigned long long)I_ub_fp);
        printf("PASS [Thm 2]:       C_Buser < 2.5195 | BK25 < 7.9365 | KLS14 < 5.8989\n");
        printf("PASS [Thm 1 8/pi]:  8/pi < 2.5465    | BK25 < 7.9789 | KLS14 < 5.9304\n");
    }
    return 1;
}

/* Minimal strict JSON parser tailored to cert_20c_buser.json (zero external libs) */
static const char *find_key(const char *buf, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(buf, pat);
    if (!p) { fprintf(stderr, "Missing JSON key: %s\n", key); exit(2); }
    p = strchr(p + strlen(pat), ':');
    if (!p) exit(2);
    return p + 1;
}

static u128 parse_u128(const char **pp) {
    const char *p = *pp;
    while (*p && (*p < '0' || *p > '9')) p++;
    u128 v = 0;
    while (*p >= '0' && *p <= '9') { v = v * 10 + (u128)(*p - '0'); p++; }
    *pp = p;
    return v;
}

static Rat parse_rat_pair(const char **pp) {
    u128 n = parse_u128(pp);
    u128 d = parse_u128(pp);
    return rat_norm(n, d);
}

static void load_cert(const char *path, Cert *C) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror(path); exit(2); }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = malloc((size_t)sz + 1);
    if (!buf) exit(2);
    if ((long)fread(buf, 1, (size_t)sz, fp) != sz) exit(2);
    buf[sz] = '\0';
    fclose(fp);

    const char *p;
    p = find_key(buf, "scale"); C->scale = parse_u128(&p);
    p = find_key(buf, "pi_lb"); C->pi_lb = parse_rat_pair(&p);
    p = find_key(buf, "w0"); C->w0 = parse_rat_pair(&p);
    p = find_key(buf, "a"); C->a = parse_rat_pair(&p);
    p = find_key(buf, "sqrt_a_ub_fp"); C->sqrt_a_ub_fp = parse_u128(&p);
    p = find_key(buf, "U_max"); C->U_max = parse_u128(&p);

    /* Parse atoms array */
    const char *ap = find_key(buf, "atoms");
    const char *aend = strstr(ap, "\"U_max\"");
    C->n_atoms = 0;
    const char *cur = ap;
    while (cur < aend) {
        const char *ks = strstr(cur, "\"s\"");
        if (!ks || ks >= aend) break;
        const char *q = strchr(ks + 3, ':') + 1;
        C->atoms[C->n_atoms].s = parse_rat_pair(&q);
        const char *kc = strstr(q, "\"c\"");
        q = strchr(kc + 3, ':') + 1;
        C->atoms[C->n_atoms].c = parse_rat_pair(&q);
        const char *ki = strstr(q, "\"inv_sqrt_s_ub_fp\"");
        q = strchr(ki + 18, ':') + 1;
        C->atoms[C->n_atoms].inv_sqrt_s_ub_fp = parse_u128(&q);
        C->n_atoms++;
        cur = q;
    }

    /* Parse grid array */
    const char *gp = find_key(buf, "grid");
    const char *gend = strstr(gp, "\"claimed_bounds\"");
    C->n_grid = 0;
    cur = strchr(gp, '[');
    cur++; /* inside outer '[' */
    while (cur < gend) {
        const char *lb = strchr(cur, '[');
        if (!lb || lb >= gend) break;
        const char *q = lb + 1;
        C->grid[C->n_grid++] = parse_rat_pair(&q);
        cur = strchr(q, ']');
        if (!cur) break;
        cur++;
    }

    p = find_key(buf, "I_ub_fp"); C->claimed_I_ub_fp = parse_u128(&p);
    p = find_key(buf, "C_buser_ub_rat"); C->claimed_C_buser = parse_rat_pair(&p);
    p = find_key(buf, "C_20c_BK2026_ub_rat"); C->claimed_BK = parse_rat_pair(&p);
    p = find_key(buf, "C_20c_KLS14_ub_rat"); C->claimed_KLS14 = parse_rat_pair(&p);
    p = find_key(buf, "C_thm1_8overpi_ub_rat"); C->claimed_thm1_C = parse_rat_pair(&p);
    p = find_key(buf, "C_20c_thm1_BK2026_ub_rat"); C->claimed_thm1_BK = parse_rat_pair(&p);
    p = find_key(buf, "C_20c_thm1_KLS14_ub_rat"); C->claimed_thm1_KLS14 = parse_rat_pair(&p);
    p = find_key(buf, "C_P_BK2026"); C->C_P_BK = parse_rat_pair(&p);
    p = find_key(buf, "C_P_KLS14"); C->C_P_KLS14 = parse_rat_pair(&p);

    free(buf);
}

static void expect_reject(const char *label, const Cert *bad) {
    const char *err = NULL;
    if (verify_cert(bad, 0, &err)) {
        fprintf(stderr, "SECURITY FAILURE: %s was NOT rejected!\n", label);
        exit(1);
    }
    printf("  TAMPER REJECTED [%s] -> %s\n", label, err);
}

int main(int argc, char **argv) {
    const char *path = (argc > 1) ? argv[1] : "cert_20c_buser.json";
    Cert C;
    load_cert(path, &C);

    printf("=== verify_20c_exact.c (Zero-Float C11 Exact u128/u256 Verifier) ===\n");
    const char *err = NULL;
    if (!verify_cert(&C, 1, &err)) {
        fprintf(stderr, "VERIFICATION FAILED: %s\n", err);
        return 1;
    }

    printf("\n=== Running 12 Adversarial Tamper Tests ===\n");
    Cert B;
    B = C; B.w0 = rat_norm(B.w0.num - 500, B.w0.den); expect_reject("T01: lower w0", &B);
    B = C; B.atoms[0].c = rat_norm(B.atoms[0].c.num - 1000, B.atoms[0].c.den); expect_reject("T02: lower c_1", &B);
    B = C; B.atoms[0].s = rat_norm(B.atoms[0].s.num + 100, B.atoms[0].s.den); expect_reject("T03: shift s_1", &B);
    B = C; B.atoms[2].c = rat_norm(1, 1000000); expect_reject("T04: drop atom 3", &B);
    B = C; B.atoms[4].c = rat_norm(1, 1000000); expect_reject("T05: drop atom 5", &B);
    B = C; B.U_max -= 50; B.grid[B.n_grid - 1] = rat_norm(B.U_max, 1); expect_reject("T06: shrink U_max", &B);
    B = C; B.grid[0] = rat_norm(101, 100); expect_reject("T07: grid[0] != 1", &B);
    B = C; { Rat t = B.grid[10]; B.grid[10] = B.grid[11]; B.grid[11] = t; } expect_reject("T08: grid swap", &B);
    B = C; B.sqrt_a_ub_fp -= 1; expect_reject("T09: fake sqrt_a_ub_fp", &B);
    B = C; B.claimed_C_buser = rat_norm(25190, 10000); expect_reject("T10: fake C_buser=2.5190", &B);
    B = C; B.claimed_KLS14 = rat_norm(58980, 10000); expect_reject("T11: fake KLS14=5.8980", &B);
    B = C; B.pi_lb = rat_norm(315, 100); expect_reject("T12: fake pi_lb=3.15", &B);

    printf("\nALL C11 CHECKS PASSED (12/12 tampers rejected)!\n");
    return 0;
}
