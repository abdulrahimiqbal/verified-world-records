/*
 * verify_13b_exact.c — Standalone C11 ZERO-FLOAT Exact Interval-Arithmetic Verifier
 * for Constant 13b (Upper Bound on Lebesgue's 1914 Universal Covering Problem).
 *
 * STRICT ZERO-FLOAT GUARANTEE:
 *   - Compiles with: clang -O2 -std=c11 -Wall -Wextra -Werror verify_13b_exact.c -o verify_13b_exact
 *   - ZERO <math.h>, ZERO IEEE-754 floating-point arithmetic anywhere in any proof/math routine.
 *   - Uses 128-bit pure-integer outward-rounded interval arithmetic at binary scale S = 2^54
 *     (precision ~5.5e-17, strictly sharper than IEEE-754 double, immune to FP compiler flags).
 *   - Working precision WBITS = 100 for Machin pi and octant-reduced alternating Taylor sin/cos.
 *
 * Independently verifies the exact same certificate file (cert_13b_tree.txt) as verify_13b_exact.py,
 * proves the exact zero-discretization-error area bound area(Omega*) < 0.84409176 < 0.8440935944,
 * and runs a 12-test adversarial tamper suite (--tamper).
 */

#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;

/* ============================================================================
 * 1. PURE-INTEGER OUTWARD-ROUNDED INTERVAL ARITHMETIC (SCALE S = 2^54)
 * ============================================================================ */

#define BITS 54
#define S_VAL ((int64_t)1 << BITS)
#define HALF_VAL ((int64_t)1 << (BITS - 1))
#define INF_SENTINEL ((int64_t)256 * S_VAL)
#define WBITS 100
#define SHIFT_W (WBITS - BITS)
#define WS_VAL ((i128)1 << WBITS)

typedef struct {
    int64_t lo, hi;
} Iv;

typedef struct {
    Iv x, y;
} Pt;

typedef struct {
    i128 num, den;
} Frac;

static const Iv IV_ZERO = {0, 0};
static const Iv IV_ONE  = {S_VAL, S_VAL};
static const Iv IV_HALF = {HALF_VAL, HALF_VAL};

static inline int64_t rshift_floor(i128 x, int sh) {
    if (x >= 0) return (int64_t)(x >> sh);
    i128 ax = -x;
    i128 q = (ax + (((i128)1 << sh) - 1)) >> sh;
    return (int64_t)(-q);
}

static inline int64_t rshift_ceil(i128 x, int sh) {
    if (x >= 0) return (int64_t)((x + (((i128)1 << sh) - 1)) >> sh);
    i128 ax = -x;
    return (int64_t)(-(ax >> sh));
}

static inline i128 div_floor_128(i128 num, i128 den) {
    /* den > 0 */
    i128 q = num / den;
    i128 r = num % den;
    if (r < 0) q -= 1;
    return q;
}

static inline i128 div_ceil_128(i128 num, i128 den) {
    /* den > 0 */
    i128 q = num / den;
    i128 r = num % den;
    if (r > 0) q += 1;
    return q;
}

static inline u128 isqrt_u128(u128 n) {
    if (n < 2) return n;
    int bits = 0;
    u128 tmp = n;
    while (tmp > 0) { bits++; tmp >>= 1; }
    u128 x = (u128)1 << ((bits + 1) >> 1);
    for (;;) {
        u128 y = (x + n / x) >> 1;
        if (y >= x) return x;
        x = y;
    }
}

static inline Iv iv_from_frac(i128 num, i128 den) {
    if (den < 0) { num = -num; den = -den; }
    if (den == 0) { fprintf(stderr, "FATAL: iv_from_frac den=0\n"); exit(2); }
    i128 ns = num << BITS;
    return (Iv){ (int64_t)div_floor_128(ns, den), (int64_t)div_ceil_128(ns, den) };
}

static inline Iv iv_from_int(int64_t k) {
    int64_t v = k * S_VAL;
    return (Iv){v, v};
}

static inline Iv iv_add(Iv a, Iv b) { return (Iv){a.lo + b.lo, a.hi + b.hi}; }
static inline Iv iv_sub(Iv a, Iv b) { return (Iv){a.lo - b.hi, a.hi - b.lo}; }
static inline Iv iv_neg(Iv a)       { return (Iv){-a.hi, -a.lo}; }

static inline Iv iv_mul(Iv a, Iv b) {
    i128 p1 = (i128)a.lo * b.lo;
    i128 p2 = (i128)a.lo * b.hi;
    i128 p3 = (i128)a.hi * b.lo;
    i128 p4 = (i128)a.hi * b.hi;
    i128 lo = p1 < p2 ? p1 : p2;
    if (p3 < lo) lo = p3;
    if (p4 < lo) lo = p4;
    i128 hi = p1 > p2 ? p1 : p2;
    if (p3 > hi) hi = p3;
    if (p4 > hi) hi = p4;
    return (Iv){ rshift_floor(lo, BITS), rshift_ceil(hi, BITS) };
}

static inline Iv iv_mul_int(Iv a, int64_t k) {
    if (k >= 0) return (Iv){a.lo * k, a.hi * k};
    return (Iv){a.hi * k, a.lo * k};
}

static inline Iv iv_div_int(Iv a, int64_t d) {
    /* Exact outward division by integer d > 0 without scaling d */
    if (d <= 0) { fprintf(stderr, "FATAL: iv_div_int d<=0\n"); exit(2); }
    return (Iv){ (int64_t)div_floor_128((i128)a.lo, (i128)d),
                 (int64_t)div_ceil_128((i128)a.hi, (i128)d) };
}

static inline Iv iv_div(Iv a, Iv b) {
    if (b.lo <= 0 && b.hi >= 0) {
        fprintf(stderr, "FATAL: iv_div straddling zero\n");
        exit(2);
    }
    int64_t nums[2] = {a.lo, a.hi};
    int64_t dens[2] = {b.lo, b.hi};
    int init = 0;
    int64_t lo = 0, hi = 0;
    for (int i = 0; i < 2; i++) {
        i128 ns = (i128)nums[i] << BITS;
        for (int j = 0; j < 2; j++) {
            i128 d = dens[j];
            int64_t qlo, qhi;
            if (d > 0) {
                qlo = (int64_t)div_floor_128(ns, d);
                qhi = (int64_t)div_ceil_128(ns, d);
            } else {
                qlo = (int64_t)div_floor_128(-ns, -d);
                qhi = (int64_t)div_ceil_128(-ns, -d);
            }
            if (!init || qlo < lo) lo = qlo;
            if (!init || qhi > hi) hi = qhi;
            init = 1;
        }
    }
    return (Iv){lo, hi};
}

static inline Iv iv_sq(Iv a) {
    if (a.lo >= 0) {
        return (Iv){ rshift_floor((i128)a.lo * a.lo, BITS),
                     rshift_ceil((i128)a.hi * a.hi, BITS) };
    }
    if (a.hi <= 0) {
        return (Iv){ rshift_floor((i128)a.hi * a.hi, BITS),
                     rshift_ceil((i128)a.lo * a.lo, BITS) };
    }
    int64_t m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return (Iv){ 0, rshift_ceil((i128)m * m, BITS) };
}

static inline Iv iv_sqrt(Iv a) {
    if (a.hi < 0) { fprintf(stderr, "FATAL: iv_sqrt negative\n"); exit(2); }
    int64_t lo = 0;
    if (a.lo > 0) lo = (int64_t)isqrt_u128((u128)a.lo << BITS);
    int64_t hi = 0;
    if (a.hi > 0) {
        u128 target = (u128)a.hi << BITS;
        u128 r = isqrt_u128(target);
        hi = (int64_t)((r * r == target) ? r : r + 1);
    }
    return (Iv){lo, hi};
}

static inline Iv iv_half(Iv a) {
    return (Iv){ rshift_floor(a.lo, 1), rshift_ceil(a.hi, 1) };
}

static inline Iv iv_abs(Iv a) {
    if (a.lo >= 0) return a;
    if (a.hi <= 0) return (Iv){-a.hi, -a.lo};
    return (Iv){0, (-a.lo > a.hi) ? -a.lo : a.hi};
}

static inline Iv iv_hull(Iv a, Iv b) {
    return (Iv){ a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi };
}

static void fmt_fixed(int64_t v, int ceil_flag, int digits, char *buf, size_t sz) {
    int neg = v < 0;
    u128 av = neg ? (u128)(-v) : (u128)v;
    u128 scale = 1;
    for (int i = 0; i < digits; i++) scale *= 10;
    u128 prod = av * scale;
    u128 num;
    if ((ceil_flag && !neg) || (!ceil_flag && neg)) {
        num = (prod + (((u128)1 << BITS) - 1)) >> BITS;
    } else {
        num = prod >> BITS;
    }
    unsigned long long ip = (unsigned long long)(num / scale);
    unsigned long long fp = (unsigned long long)(num % scale);
    snprintf(buf, sz, "%s%llu.%0*llu", neg ? "-" : "", ip, digits, fp);
}

static void print_iv(Iv a, int digits) {
    char b1[64], b2[64];
    fmt_fixed(a.lo, 0, digits, b1, sizeof(b1));
    fmt_fixed(a.hi, 1, digits, b2, sizeof(b2));
    printf("[%s, %s]", b1, b2);
}

/* ============================================================================
 * 2. PROVED EXACT TRANSCENDENTALS AT WBITS = 100 -> BITS = 54 (ZERO FLOATS!)
 * ============================================================================ */

static i128 PI_W_LO, PI_W_HI;
static Iv PI_IV, TWO_PI_IV, HALF_PI_IV, SQRT3_IV, INV_SQRT3_IV;

static void atan_inv_int_w(int q, i128 *out_lo, i128 *out_hi) {
    /* Exact alternating series for atan(1/q) at scale 2^100 (q >= 5) */
    i128 q2 = (i128)q * q;
    i128 cur = WS_VAL / q;
    i128 lo = 0, hi = 0;
    int k = 0;
    for (;;) {
        int d = 2 * k + 1;
        i128 t_lo = cur / d;
        i128 t_hi = t_lo + 2; /* includes cur truncation margin <= 1 */
        if ((k & 1) == 0) {
            hi = lo + t_hi;
            lo = lo + t_lo;
            if (t_hi <= 4) {
                *out_lo = lo - t_hi;
                *out_hi = hi;
                return;
            }
        } else {
            hi = hi - t_lo;
            lo = lo - t_hi;
            if (t_hi <= 4) {
                *out_lo = lo;
                *out_hi = hi + t_hi;
                return;
            }
        }
        cur = cur / q2;
        k++;
    }
}

static void init_constants(void) {
    i128 a5_lo, a5_hi, a239_lo, a239_hi;
    atan_inv_int_w(5, &a5_lo, &a5_hi);
    atan_inv_int_w(239, &a239_lo, &a239_hi);
    PI_W_LO = 16 * a5_lo - 4 * a239_hi;
    PI_W_HI = 16 * a5_hi - 4 * a239_lo;
    PI_IV = (Iv){ rshift_floor(PI_W_LO, SHIFT_W), rshift_ceil(PI_W_HI, SHIFT_W) };
    TWO_PI_IV = (Iv){ PI_IV.lo << 1, PI_IV.hi << 1 };
    HALF_PI_IV = iv_half(PI_IV);
    SQRT3_IV = iv_sqrt(iv_from_int(3));
    INV_SQRT3_IV = iv_div(IV_ONE, SQRT3_IV);
}

static void sin_cos_point_w(i128 x_w, Iv *out_s, Iv *out_c) {
    /* Exact octant-reduced alternating Taylor enclosure at WBITS = 100!
     * Reduces x_w modulo pi/2 into [-pi/4, pi/4] so |r| <= 0.786, then degree 34
     * gives |r|^34 / 34! < 1e-42 << 2^-100! */
    i128 hp_lo = PI_W_LO >> 1;
    i128 hp_hi = (PI_W_HI + 1) >> 1;
    i128 hp_mid = (hp_lo + hp_hi) >> 1;
    i128 qp_mid = hp_mid >> 1;

    /* Nearest multiple k of pi/2: */
    i128 k;
    if (x_w >= 0) k = (x_w + qp_mid) / hp_mid;
    else          k = -((-x_w + qp_mid) / hp_mid);

    i128 r_lo, r_hi;
    if (k >= 0) {
        r_lo = x_w - k * hp_hi;
        r_hi = x_w - k * hp_lo;
    } else {
        r_lo = x_w - k * hp_lo;
        r_hi = x_w - k * hp_hi;
    }
    i128 r_mid = (r_lo + r_hi) >> 1;
    i128 rad = (r_hi - r_lo + 1) >> 1;

    /* Evaluate sin(r_mid), cos(r_mid) via iterative term update term_d = term_{d-1} * r_mid / (WS * d).
     * Compute mul with exact 128-bit split (|r_mid| < WS, |term| <= WS):
     * Split 100-bit integers into 50-bit hi/lo parts so no 200-bit overflow! */
    i128 sin_s = 0;
    i128 cos_s = WS_VAL;
    i128 term = WS_VAL;
    i128 ar = r_mid >= 0 ? r_mid : -r_mid;
    int r_neg = r_mid < 0;
    u128 ar_hi = (u128)ar >> 50;
    u128 ar_lo = (u128)ar & (((u128)1 << 50) - 1);

    for (int deg = 1; deg <= 36; deg++) {
        int t_neg = term < 0;
        u128 at = t_neg ? (u128)(-term) : (u128)term;
        u128 at_hi = at >> 50;
        u128 at_lo = at & (((u128)1 << 50) - 1);
        /* (at * ar) >> 100 = at_hi*ar_hi + ((at_hi*ar_lo + at_lo*ar_hi) >> 50) + (at_lo*ar_lo >> 100) */
        u128 mid_sum = at_hi * ar_lo + at_lo * ar_hi + ((at_lo * ar_lo) >> 50);
        u128 prod_s = at_hi * ar_hi + (mid_sum >> 50);
        u128 q = prod_s / (u128)deg;
        int res_neg = t_neg ^ r_neg;
        term = res_neg ? -(i128)q : (i128)q;
        int m4 = deg & 3;
        if (m4 == 1)      sin_s += term;
        else if (m4 == 2) cos_s -= term;
        else if (m4 == 3) sin_s -= term;
        else              cos_s += term;
    }

    /* Rigorous pad: 36 terms * 4 + truncation < 2 + rad + 64 <= rad + 256 (<< 2^46!) */
    i128 pad = rad + 256;
    i128 s_lo = sin_s - pad, s_hi = sin_s + pad;
    i128 c_lo = cos_s - pad, c_hi = cos_s + pad;
    if (s_lo < -WS_VAL) s_lo = -WS_VAL;
    if (s_hi >  WS_VAL) s_hi =  WS_VAL;
    if (c_lo < -WS_VAL) c_lo = -WS_VAL;
    if (c_hi >  WS_VAL) c_hi =  WS_VAL;

    Iv sv = { rshift_floor(s_lo, SHIFT_W), rshift_ceil(s_hi, SHIFT_W) };
    Iv cv = { rshift_floor(c_lo, SHIFT_W), rshift_ceil(c_hi, SHIFT_W) };

    int qmod = (int)(((k % 4) + 4) % 4);
    if (qmod == 0)      { *out_s = sv;         *out_c = cv; }
    else if (qmod == 1) { *out_s = cv;         *out_c = iv_neg(sv); }
    else if (qmod == 2) { *out_s = iv_neg(sv); *out_c = iv_neg(cv); }
    else                { *out_s = iv_neg(cv); *out_c = sv; }
}

static inline void iv_sin_cos(Iv x, Iv *out_s, Iv *out_c) {
    int64_t mid = rshift_floor((i128)x.lo + x.hi, 1);
    int64_t rad = rshift_ceil((i128)x.hi - x.lo, 1);
    Iv sv, cv;
    sin_cos_point_w((i128)mid << SHIFT_W, &sv, &cv);
    if (rad == 0) { *out_s = sv; *out_c = cv; return; }
    sv.lo -= rad; if (sv.lo < -S_VAL) sv.lo = -S_VAL;
    sv.hi += rad; if (sv.hi >  S_VAL) sv.hi =  S_VAL;
    cv.lo -= rad; if (cv.lo < -S_VAL) cv.lo = -S_VAL;
    cv.hi += rad; if (cv.hi >  S_VAL) cv.hi =  S_VAL;
    *out_s = sv;
    *out_c = cv;
}

static inline Iv iv_sin(Iv x) { Iv s, c; iv_sin_cos(x, &s, &c); return s; }

static inline Iv iv_sin_small_pos(Iv x) {
    /* Exact monotonic alternating Taylor on 0 <= x.lo <= x.hi <= 1/8 */
    if (x.lo < 0 || x.hi < x.lo || x.hi > (S_VAL >> 3)) {
        fprintf(stderr, "FATAL: iv_sin_small_pos out of range\n");
        exit(2);
    }
    int64_t lo, hi;
    {
        int64_t t = x.lo;
        if (t == 0) { lo = 0; }
        else {
            int64_t t2_lo = rshift_floor((i128)t * t, BITS);
            int64_t t2_hi = rshift_ceil((i128)t * t, BITS);
            int64_t t3_hi = rshift_ceil((i128)t2_hi * t, BITS);
            int64_t t4_lo = rshift_floor((i128)t2_lo * t2_lo, BITS);
            int64_t t5_lo = rshift_floor((i128)t4_lo * t, BITS);
            int64_t t7_hi = (t5_lo / 2000) + 4;
            lo = t - ((t3_hi + 5) / 6) + (t5_lo / 120) - t7_hi;
            if (lo < 0) lo = 0;
        }
    }
    {
        int64_t t = x.hi;
        if (t == 0) { hi = 0; }
        else {
            int64_t t2_lo = rshift_floor((i128)t * t, BITS);
            int64_t t3_lo = rshift_floor((i128)t2_lo * t, BITS);
            int64_t t2_hi = rshift_ceil((i128)t * t, BITS);
            int64_t t4_hi = rshift_ceil((i128)t2_hi * t2_hi, BITS);
            int64_t t5_hi = rshift_ceil((i128)t4_hi * t, BITS);
            hi = t - (t3_lo / 6) + ((t5_hi + 119) / 120);
            if (hi > S_VAL) hi = S_VAL;
        }
    }
    return (Iv){lo, hi};
}

static inline int64_t iv_cos_small_pos_lo(int64_t t_hi) {
    if (t_hi < 0 || t_hi > (S_VAL >> 3)) {
        fprintf(stderr, "FATAL: iv_cos_small_pos_lo out of range\n");
        exit(2);
    }
    if (t_hi == 0) return S_VAL;
    int64_t t2_lo = rshift_floor((i128)t_hi * t_hi, BITS);
    int64_t t2_hi = rshift_ceil((i128)t_hi * t_hi, BITS);
    int64_t t4_lo = rshift_floor((i128)t2_lo * t2_lo, BITS);
    int64_t t4_hi = rshift_ceil((i128)t2_hi * t2_hi, BITS);
    int64_t t6_hi = rshift_ceil((i128)t4_hi * t2_hi, BITS);
    return S_VAL - ((t2_hi + 1) >> 1) + (t4_lo / 24) - ((t6_hi + 719) / 720);
}

static Iv atan_pt(int64_t v) {
    if (v == 0) return IV_ZERO;
    int neg = v < 0;
    int64_t av = neg ? -v : v;
    Iv iv_t = {av, av};
    int reds = 0;
    while (iv_t.hi > (S_VAL >> 4) && reds < 5) {
        Iv denom = iv_add(IV_ONE, iv_sqrt(iv_add(IV_ONE, iv_sq(iv_t))));
        iv_t = iv_div(iv_t, denom);
        reds++;
    }
    Iv t2 = iv_sq(iv_t);
    Iv pw = iv_t;
    Iv acc = IV_ZERO;
    for (int k = 0; k < 14; k++) {
        Iv term = iv_div_int(pw, 2 * k + 1);
        acc = (k & 1) == 0 ? iv_add(acc, term) : iv_sub(acc, term);
        pw = iv_mul(pw, t2);
    }
    int64_t rem = (pw.hi / 29) + 2;
    Iv res = { (acc.lo - rem) << reds, (acc.hi + rem) << reds };
    return neg ? iv_neg(res) : res;
}

static Iv iv_atan(Iv x) {
    Iv r0 = atan_pt(x.lo);
    Iv r1 = atan_pt(x.hi);
    return (Iv){r0.lo, r1.hi};
}

static Iv iv_atan2(Iv y, Iv x) {
    /* Octant-safe atan2 keeping |ratio| <= 2 in all branches (zero int64 overflow!) */
    int64_t ax_hi = iv_abs(x).hi;
    int64_t ay_hi = iv_abs(y).hi;
    if (x.lo > 0 && ay_hi <= x.lo) return iv_atan(iv_div(y, x));
    if (y.lo > 0 && ax_hi <= y.lo) return iv_sub(HALF_PI_IV, iv_atan(iv_div(x, y)));
    if (y.hi < 0 && ax_hi <= -y.hi) return iv_sub(iv_neg(HALF_PI_IV), iv_atan(iv_div(x, y)));
    if (x.hi < 0 && ay_hi <= -x.hi) {
        Iv a = iv_atan(iv_div(y, x));
        if (y.lo >= 0) return iv_add(a, PI_IV);
        if (y.hi <= 0) return iv_sub(a, PI_IV);
        fprintf(stderr, "FATAL: iv_atan2 branch cut\n");
        exit(2);
    }
    if (y.lo > 0) return iv_sub(HALF_PI_IV, iv_atan(iv_div(x, y)));
    if (y.hi < 0) return iv_sub(iv_neg(HALF_PI_IV), iv_atan(iv_div(x, y)));
    if (x.lo > 0) return iv_atan(iv_div(y, x));
    if (x.hi < 0) {
        Iv a = iv_atan(iv_div(y, x));
        if (y.lo >= 0) return iv_add(a, PI_IV);
        if (y.hi <= 0) return iv_sub(a, PI_IV);
    }
    fprintf(stderr, "FATAL: iv_atan2 origin/branch cut\n");
    exit(2);
}

/* ============================================================================
 * 3. EXACT 2D GEOMETRY PRIMITIVES
 * ============================================================================ */

static inline Iv pt_dot(Pt a, Pt b) { return iv_add(iv_mul(a.x, b.x), iv_mul(a.y, b.y)); }
static inline Iv pt_dist2(Pt a, Pt b) { return iv_add(iv_sq(iv_sub(a.x, b.x)), iv_sq(iv_sub(a.y, b.y))); }

static Pt pt_line_inter(Pt n1, Iv d1, Pt n2, Iv d2) {
    Iv det = iv_sub(iv_mul(n1.x, n2.y), iv_mul(n1.y, n2.x));
    Iv x = iv_div(iv_sub(iv_mul(d1, n2.y), iv_mul(d2, n1.y)), det);
    Iv y = iv_div(iv_sub(iv_mul(n1.x, d2), iv_mul(n2.x, d1)), det);
    return (Pt){x, y};
}

static Pt pt_cc_inter(Pt c1, Pt c2, int sign) {
    Iv dx = iv_sub(c2.x, c1.x);
    Iv dy = iv_sub(c2.y, c1.y);
    Iv d2 = iv_add(iv_sq(dx), iv_sq(dy));
    Iv d  = iv_sqrt(d2);
    Iv xm = iv_half(iv_add(c1.x, c2.x));
    Iv ym = iv_half(iv_add(c1.y, c2.y));
    Iv d2q = (Iv){ rshift_floor(d2.lo, 2), rshift_ceil(d2.hi, 2) };
    Iv h  = iv_sqrt(iv_sub(IV_ONE, d2q));
    Iv rx = iv_mul(h, iv_div(iv_neg(dy), d));
    Iv ry = iv_mul(h, iv_div(dx, d));
    if (sign > 0) return (Pt){ iv_add(xm, rx), iv_add(ym, ry) };
    return (Pt){ iv_sub(xm, rx), iv_sub(ym, ry) };
}

static Pt pt_cl_inter(Pt c, Pt n, Iv d_line, int sign) {
    Iv delta = iv_sub(d_line, pt_dot(c, n));
    Iv p0x = iv_add(c.x, iv_mul(delta, n.x));
    Iv p0y = iv_add(c.y, iv_mul(delta, n.y));
    Iv h = iv_sqrt(iv_sub(IV_ONE, iv_sq(delta)));
    Iv tx = iv_neg(n.y), ty = n.x;
    if (sign > 0) return (Pt){ iv_add(p0x, iv_mul(h, tx)), iv_add(p0y, iv_mul(h, ty)) };
    return (Pt){ iv_sub(p0x, iv_mul(h, tx)), iv_sub(p0y, iv_mul(h, ty)) };
}

static Iv exact_arc_green(Pt c, Pt p1, Pt p2) {
    Iv ux = iv_sub(p1.x, c.x), uy = iv_sub(p1.y, c.y);
    Iv vx = iv_sub(p2.x, c.x), vy = iv_sub(p2.y, c.y);
    Iv dot = iv_add(iv_mul(ux, vx), iv_mul(uy, vy));
    Iv cr  = iv_sub(iv_mul(ux, vy), iv_mul(uy, vx));
    Iv da  = iv_atan2(cr, dot);
    Iv dy  = iv_sub(p2.y, p1.y);
    Iv dx  = iv_sub(p2.x, p1.x);
    Iv val = iv_sub(iv_add(da, iv_mul(c.x, dy)), iv_mul(c.y, dx));
    return iv_half(val);
}

static inline Iv seg_green(Pt p1, Pt p2) {
    return iv_half(iv_sub(iv_mul(p1.x, p2.y), iv_mul(p2.x, p1.y)));
}

static inline Iv seg_green_shifted(Pt p1, Pt p2, Pt o) {
    Pt q1 = { iv_sub(p1.x, o.x), iv_sub(p1.y, o.y) };
    Pt q2 = { iv_sub(p2.x, o.x), iv_sub(p2.y, o.y) };
    return seg_green(q1, q2);
}

static inline Iv iv_t_minus_sin_t(Iv da) {
    /* Monotone strictly increasing function f(t) = t - sin(t) (f'(t) = 1 - cos(t) >= 0).
     * For all t >= 0: t^3/6 - t^5/120 <= t - sin(t) <= t^3/6 (exact alternating Taylor!). */
    int64_t pts[2] = {da.lo, da.hi};
    int64_t out[2];
    for (int side = 0; side < 2; side++) {
        int64_t t = pts[side];
        int neg = t < 0;
        int64_t at = neg ? -t : t;
        if (at <= (S_VAL >> 3)) {
            int64_t t2_lo = rshift_floor((i128)at * at, BITS);
            int64_t t2_hi = rshift_ceil((i128)at * at, BITS);
            int64_t t3_lo = rshift_floor((i128)t2_lo * at, BITS);
            int64_t t3_hi = rshift_ceil((i128)t2_hi * at, BITS);
            int64_t t4_lo = rshift_floor((i128)t2_lo * t2_lo, BITS);
            int64_t t4_hi = rshift_ceil((i128)t2_hi * t2_hi, BITS);
            int64_t t5_lo = rshift_floor((i128)t4_lo * at, BITS);
            int64_t t5_hi = rshift_ceil((i128)t4_hi * at, BITS);
            int64_t t7_hi = rshift_ceil((i128)rshift_ceil((i128)t5_hi * t2_hi, BITS), 0);
            int64_t flo = (t3_lo / 6) - ((t5_hi + 119) / 120);
            if (flo < 0) flo = 0;
            int64_t fhi = ((t3_hi + 5) / 6) - (t5_lo / 120) + ((t7_hi + 5039) / 5040);
            if (!neg) out[side] = (side == 0) ? flo : fhi;
            else      out[side] = (side == 0) ? -fhi : -flo;
        } else {
            Iv ivt = {t, t};
            Iv diff = iv_sub(ivt, iv_sin(ivt));
            out[side] = (side == 0) ? diff.lo : diff.hi;
        }
    }
    return (Iv){out[0], out[1]};
}

static Iv exact_arc_green_shifted(Pt c, Pt p1, Pt p2, Pt o) {
    /* Exact identity: arc_green(c, p1, p2) = seg_green(p1-o, p2-o) + 0.5*(da - sin(da))!
     * Eliminates O(da) ULP accumulation across 2048 tiny staircase steps! */
    Iv ux = iv_sub(p1.x, c.x), uy = iv_sub(p1.y, c.y);
    Iv vx = iv_sub(p2.x, c.x), vy = iv_sub(p2.y, c.y);
    Iv dot = iv_add(iv_mul(ux, vx), iv_mul(uy, vy));
    Iv cr  = iv_sub(iv_mul(ux, vy), iv_mul(uy, vx));
    Iv da  = iv_atan2(cr, dot);
    return iv_add(seg_green_shifted(p1, p2, o), iv_half(iv_t_minus_sin_t(da)));
}

static Pt rot_normal_exact(int deg30, Iv sin_s, Iv cos_s) {
    int m = ((deg30 % 12) + 12) % 12;
    Iv h = IV_HALF;
    Iv s3h = iv_half(SQRT3_IV);
    Iv nh = iv_neg(h), ns3h = iv_neg(s3h), n1 = iv_neg(IV_ONE);
    Pt tab[12] = {
        {IV_ONE, IV_ZERO}, {s3h, h}, {h, s3h}, {IV_ZERO, IV_ONE},
        {nh, s3h}, {ns3h, h}, {n1, IV_ZERO}, {ns3h, nh},
        {nh, ns3h}, {IV_ZERO, n1}, {h, ns3h}, {s3h, nh}
    };
    Pt b = tab[m];
    return (Pt){ iv_sub(iv_mul(b.x, cos_s), iv_mul(b.y, sin_s)),
                 iv_add(iv_mul(b.y, cos_s), iv_mul(b.x, sin_s)) };
}

/* ============================================================================
 * 4. EXACT COVER GEOMETRY & MONOTONE CIRCULAR-ARC STAIRCASE AREA PROOF
 * ============================================================================ */

typedef struct {
    Iv sigma_rad, sin_s, cos_s;
    Pt n_BC, n_AB, n_FA, n_EF, n_DE, n_CD;
    Pt n_C, n_E, n_E0, n_Cp;
    Pt Pv[8];
    Pt u_M, v_M, A1_l;
    Pt P_R, P_L;
    Iv x_R, t_R, x_L_max, min_d2_Lpth;
    Iv area_P, area_S, area_EH, area_AH_lo, area_AH_hi, area_Omega_cert;
} Geom;

static inline Pt to_loc_g(const Geom *g, Pt p) { return (Pt){ pt_dot(p, g->v_M), pt_dot(p, g->u_M) }; }
static inline Pt fr_loc_g(const Geom *g, Pt p) {
    return (Pt){ iv_add(iv_mul(p.x, g->v_M.x), iv_mul(p.y, g->u_M.x)),
                 iv_add(iv_mul(p.x, g->v_M.y), iv_mul(p.y, g->u_M.y)) };
}
static inline Pt L_x(Iv x) { return (Pt){ x, iv_sub(IV_ONE, iv_mul(SQRT3_IV, x)) }; }
static inline Pt K_x(Iv x) { return (Pt){ iv_neg(x), iv_sub(IV_ONE, iv_mul(SQRT3_IV, x)) }; }
static inline Pt N_t(Iv t) { return (Pt){ iv_neg(t), IV_HALF }; }

static inline Iv dual_x(Iv x) {
    Iv sq = iv_sqrt(iv_sub(IV_ONE, iv_mul_int(iv_sq(x), 3)));
    return iv_half(iv_add(x, sq));
}

static Pt X_xt_g(const Geom *g, Iv x, Iv t) {
    Pt p1 = pt_cc_inter(L_x(x), N_t(t), +1);
    Pt p2 = pt_cc_inter(L_x(x), N_t(t), -1);
    if (pt_dist2(p1, g->A1_l).hi < pt_dist2(p2, g->A1_l).lo) return p1;
    if (pt_dist2(p2, g->A1_l).hi < pt_dist2(p1, g->A1_l).lo) return p2;
    fprintf(stderr, "FATAL: X_xt root separation failed\n");
    exit(2);
}

static void inv_xt(Pt p, Iv *out_x, Iv *out_t) {
    Iv dy = iv_sub(IV_HALF, p.y);
    Iv dx = iv_sqrt(iv_sub(IV_ONE, iv_sq(dy)));
    Iv t1 = iv_neg(iv_add(p.x, dx));
    Iv t2 = iv_neg(iv_sub(p.x, dx));
    *out_t = (iv_abs(t1).hi < iv_abs(t2).lo) ? t1 : t2;
    Iv ompy = iv_sub(IV_ONE, p.y);
    Iv hb = iv_add(p.x, iv_mul(SQRT3_IV, ompy));
    Iv C = iv_sub(iv_add(iv_sq(p.x), iv_sq(ompy)), IV_ONE);
    Iv disc = iv_sqrt(iv_sub(iv_sq(hb), iv_mul_int(C, 4)));
    Iv x1 = (Iv){ rshift_floor((i128)hb.lo + disc.lo, 2), rshift_ceil((i128)hb.hi + disc.hi, 2) };
    Iv x2 = (Iv){ rshift_floor((i128)hb.lo - disc.hi, 2), rshift_ceil((i128)hb.hi - disc.lo, 2) };
    *out_x = (iv_abs(iv_sub(x1, IV_HALF)).hi < iv_abs(iv_sub(x2, IV_HALF)).lo) ? x1 : x2;
}

static Iv verify_sprague_exact(void) {
    Pt n_BC = rot_normal_exact(0, IV_ZERO, IV_ONE);
    Pt n_AB = rot_normal_exact(2, IV_ZERO, IV_ONE);
    Pt n_FA = rot_normal_exact(4, IV_ZERO, IV_ONE);
    Pt n_EF = rot_normal_exact(6, IV_ZERO, IV_ONE);
    Pt n_DE = rot_normal_exact(8, IV_ZERO, IV_ONE);
    Pt n_CD = rot_normal_exact(10, IV_ZERO, IV_ONE);
    Pt n_C0 = rot_normal_exact(11, IV_ZERO, IV_ONE);
    Pt n_E0 = rot_normal_exact(7, IV_ZERO, IV_ONE);
    Pt A1 = pt_line_inter(n_FA, IV_HALF, n_AB, IV_HALF);
    Pt B1 = pt_line_inter(n_AB, IV_HALF, n_BC, IV_HALF);
    Pt C2 = pt_line_inter(n_C0, IV_HALF, n_CD, IV_HALF);
    Pt C3 = pt_line_inter(n_C0, IV_HALF, n_BC, IV_HALF);
    Pt D1 = pt_line_inter(n_CD, IV_HALF, n_DE, IV_HALF);
    Pt E3 = pt_line_inter(n_E0, IV_HALF, n_DE, IV_HALF);
    Pt E2 = pt_line_inter(n_E0, IV_HALF, n_EF, IV_HALF);
    Pt F1 = pt_line_inter(n_EF, IV_HALF, n_FA, IV_HALF);
    Pt Pv[8] = {A1, B1, C3, C2, D1, E3, E2, F1};
    Iv area_P = IV_ZERO;
    for (int i = 0; i < 8; i++) area_P = iv_add(area_P, seg_green(Pv[i], Pv[(i + 1) % 8]));
    area_P = iv_abs(area_P);
    Pt P_pt = { iv_add(C2.x, n_FA.x), iv_add(C2.y, n_FA.y) };
    Pt Q_pt = { iv_add(E3.x, n_AB.x), iv_add(E3.y, n_AB.y) };
    Pt xp = pt_cc_inter(C2, E3, +1), xm = pt_cc_inter(C2, E3, -1);
    Pt X_pt = (xp.y.lo > xm.y.hi) ? xp : xm;
    Iv area_AS = iv_abs(iv_add(iv_add(exact_arc_green(E3, Q_pt, X_pt), exact_arc_green(C2, X_pt, P_pt)),
                               iv_add(seg_green(P_pt, A1), seg_green(A1, Q_pt))));
    return iv_sub(area_P, area_AS);
}

static void build_exact_geometry(Geom *g, int p_py, int q_py, int lam_n, int lam_d) {
    i128 den = (i128)q_py * q_py + (i128)p_py * p_py;
    i128 s_num = 2 * (i128)p_py * q_py;
    i128 c_num = (i128)q_py * q_py - (i128)p_py * p_py;
    if (s_num * s_num + c_num * c_num != den * den) {
        fprintf(stderr, "FATAL: Pythagorean check failed\n"); exit(2);
    }
    g->sin_s = iv_from_frac(s_num, den);
    g->cos_s = iv_from_frac(c_num, den);
    g->sigma_rad = iv_mul_int(iv_atan(iv_from_frac(p_py, q_py)), 2);

    g->n_BC = rot_normal_exact(0, IV_ZERO, IV_ONE);
    g->n_AB = rot_normal_exact(2, IV_ZERO, IV_ONE);
    g->n_FA = rot_normal_exact(4, IV_ZERO, IV_ONE);
    g->n_EF = rot_normal_exact(6, IV_ZERO, IV_ONE);
    g->n_DE = rot_normal_exact(8, IV_ZERO, IV_ONE);
    g->n_CD = rot_normal_exact(10, IV_ZERO, IV_ONE);

    g->n_C  = rot_normal_exact(11, g->sin_s, g->cos_s);
    g->n_E  = rot_normal_exact(7,  g->sin_s, g->cos_s);
    g->n_E0 = rot_normal_exact(7,  IV_ZERO,  IV_ONE);
    Pt n_F  = rot_normal_exact(5,  g->sin_s, g->cos_s);
    Pt n_B  = rot_normal_exact(1,  g->sin_s, g->cos_s);
    g->n_Cp = rot_normal_exact(11, iv_neg(g->sin_s), g->cos_s);

    Pt A1 = pt_line_inter(g->n_FA, IV_HALF, g->n_AB, IV_HALF);
    Pt B1 = pt_line_inter(g->n_AB, IV_HALF, g->n_BC, IV_HALF);
    Pt D1 = pt_line_inter(g->n_CD, IV_HALF, g->n_DE, IV_HALF);
    Pt F1 = pt_line_inter(g->n_EF, IV_HALF, g->n_FA, IV_HALF);
    Pt C2 = pt_line_inter(g->n_C,  IV_HALF, g->n_CD, IV_HALF);
    Pt C3 = pt_line_inter(g->n_C,  IV_HALF, g->n_BC, IV_HALF);
    Pt E2 = pt_line_inter(g->n_E,  IV_HALF, g->n_EF, IV_HALF);
    Pt E3 = pt_line_inter(g->n_E,  IV_HALF, g->n_DE, IV_HALF);
    Pt F3 = pt_line_inter(n_F,     IV_HALF, g->n_EF, IV_HALF);
    Pt B3 = pt_line_inter(n_B,     IV_HALF, g->n_AB, IV_HALF);

    g->Pv[0] = A1; g->Pv[1] = B1; g->Pv[2] = C3; g->Pv[3] = C2;
    g->Pv[4] = D1; g->Pv[5] = E3; g->Pv[6] = E2; g->Pv[7] = F1;

    g->u_M = g->n_DE;
    g->v_M = (Pt){ iv_half(SQRT3_IV), iv_neg(IV_HALF) };
    g->A1_l = to_loc_g(g, A1);

    Pt gp = pt_cl_inter(F3, g->n_CD, IV_HALF, +1);
    Pt gm = pt_cl_inter(F3, g->n_CD, IV_HALF, -1);
    Pt G  = (gp.x.lo > gm.x.hi) ? gp : gm;
    Pt P_pt = { iv_add(G.x, g->n_FA.x),  iv_add(G.y, g->n_FA.y) };
    Pt Q_pt = { iv_add(E3.x, g->n_AB.x), iv_add(E3.y, g->n_AB.y) };
    Pt K_pt = { iv_add(F3.x, g->n_C.x),  iv_add(F3.y, g->n_C.y) };
    Pt I_pt = { iv_add(B3.x, g->n_E.x),  iv_add(B3.y, g->n_E.y) };
    Pt H_pt = { iv_add(C3.x, g->n_EF.x), iv_add(C3.y, g->n_EF.y) };

    Pt xp = pt_cc_inter(G, E3, +1), xm = pt_cc_inter(G, E3, -1);
    Pt X_pt = (xp.y.lo > xm.y.hi) ? xp : xm;
    Pt jp = pt_cc_inter(B3, C3, +1), jm = pt_cc_inter(B3, C3, -1);
    Pt J_pt = (jp.x.hi < jm.x.lo) ? jp : jm;

    Iv area_P = IV_ZERO;
    for (int i = 0; i < 8; i++) area_P = iv_add(area_P, seg_green(g->Pv[i], g->Pv[(i + 1) % 8]));
    g->area_P = iv_abs(area_P);

    Iv area_CS = iv_abs(iv_add(iv_add(exact_arc_green(F3, K_pt, G), seg_green(G, C2)), seg_green(C2, K_pt)));
    Iv area_ES = iv_abs(iv_add(iv_add(exact_arc_green(B3, I_pt, J_pt), exact_arc_green(C3, J_pt, H_pt)),
                               iv_add(seg_green(H_pt, E2), seg_green(E2, I_pt))));
    Iv area_AS = iv_abs(iv_add(iv_add(exact_arc_green(E3, Q_pt, X_pt), exact_arc_green(G, X_pt, P_pt)),
                               iv_add(seg_green(P_pt, A1), seg_green(A1, Q_pt))));
    g->area_S = iv_sub(g->area_P, iv_add(iv_add(area_CS, area_ES), area_AS));

    /* E_H */
    Pt R_pt = pt_line_inter(n_F, IV_HALF, g->n_AB, IV_ZERO);
    Pt sp = pt_cl_inter(R_pt, g->n_BC, IV_HALF, +1), sm = pt_cl_inter(R_pt, g->n_BC, IV_HALF, -1);
    Pt S_pt = (sp.y.hi < sm.y.lo) ? sp : sm;
    Pt tp = pt_cc_inter(S_pt, B3, +1), tm = pt_cc_inter(S_pt, B3, -1);
    Pt T_pt = (pt_dist2(tp, J_pt).hi < pt_dist2(tm, J_pt).lo) ? tp : tm;
    Pt up = pt_cl_inter(C3, g->n_E0, IV_HALF, +1), um = pt_cl_inter(C3, g->n_E0, IV_HALF, -1);
    Pt U_pt = (pt_dist2(up, J_pt).hi < pt_dist2(um, J_pt).lo) ? up : um;

    Iv st_ut = pt_dot((Pt){iv_sub(S_pt.x, T_pt.x), iv_sub(S_pt.y, T_pt.y)},
                      (Pt){iv_sub(U_pt.x, T_pt.x), iv_sub(U_pt.y, T_pt.y)});
    if (st_ut.hi >= 0) { fprintf(stderr, "FATAL: ang_STU <= 90\n"); exit(2); }
    if (pt_dot(T_pt, g->n_E0).lo <= HALF_VAL || pt_dot(J_pt, g->n_E0).lo <= HALF_VAL) {
        fprintf(stderr, "FATAL: E_H not beyond L_E0\n"); exit(2);
    }
    g->area_EH = iv_abs(iv_add(iv_add(seg_green(T_pt, U_pt), exact_arc_green(C3, U_pt, J_pt)),
                               exact_arc_green(B3, J_pt, T_pt)));

    Pt G_l = to_loc_g(g, G);
    Pt E3_l = to_loc_g(g, E3);
    Iv x_mth = G_l.x;
    Iv x_pth = dual_x(x_mth);
    Iv tau = iv_neg(E3_l.x);

    Pt X_pp = X_xt_g(g, x_pth, tau);
    Pt X_00 = X_xt_g(g, IV_HALF, IV_ZERO);
    Pt X_tt = X_xt_g(g, x_mth, tau);
    Pt L_pth = L_x(x_pth);

    Iv vx = iv_sub(X_00.x, L_pth.x), vy = iv_sub(X_00.y, L_pth.y);
    Iv d2 = iv_add(iv_sq(vx), iv_sq(vy));
    Iv r_tan = iv_sqrt(iv_sub(d2, IV_ONE));
    Iv bx = iv_add(L_pth.x, iv_div(vx, d2)), by = iv_add(L_pth.y, iv_div(vy, d2));
    Iv ox = iv_div(iv_mul(r_tan, iv_neg(vy)), d2), oy = iv_div(iv_mul(r_tan, vx), d2);
    Pt t1 = {iv_add(bx, ox), iv_add(by, oy)}, t2 = {iv_sub(bx, ox), iv_sub(by, oy)};
    Pt T_tan = (pt_dist2(t1, X_pp).hi < pt_dist2(t2, X_pp).lo) ? t1 : t2;

    Iv lam_iv = iv_from_frac(lam_n, lam_d);
    Iv oml_iv = iv_from_frac(lam_d - lam_n, lam_d);
    g->P_R = (Pt){ iv_add(iv_mul(oml_iv, X_00.x), iv_mul(lam_iv, T_tan.x)),
                   iv_add(iv_mul(oml_iv, X_00.y), iv_mul(lam_iv, T_tan.y)) };
    inv_xt(g->P_R, &g->x_R, &g->t_R);
    g->x_L_max = dual_x(g->x_R);
    g->P_L = X_xt_g(g, g->x_L_max, iv_neg(g->t_R));

    /* Exact R inclusion check: min_u |p(u) - L_pth|^2 > 1 */
    Iv ax = iv_sub(g->P_L.x, g->P_R.x), ay = iv_sub(g->P_L.y, g->P_R.y);
    Iv qbx = iv_sub(g->P_R.x, L_pth.x), qby = iv_sub(g->P_R.y, L_pth.y);
    Iv qA = iv_add(iv_sq(ax), iv_sq(ay));
    Iv qB = iv_mul_int(iv_add(iv_mul(ax, qbx), iv_mul(ay, qby)), 2);
    Iv qC = iv_add(iv_sq(qbx), iv_sq(qby));
    g->min_d2_Lpth = iv_sub(qC, iv_div(iv_sq(qB), iv_mul_int(qA, 4)));
    if (g->min_d2_Lpth.lo <= S_VAL) { fprintf(stderr, "FATAL: R-inclusion failed\n"); exit(2); }

    /* Chord monotonicity checks */
    Pt N_mtR = N_t(iv_neg(g->t_R));
    Iv dot_N_PL = pt_dot((Pt){iv_sub(g->P_R.x, g->P_L.x), iv_sub(g->P_R.y, g->P_L.y)},
                         (Pt){iv_sub(g->P_L.x, N_mtR.x), iv_sub(g->P_L.y, N_mtR.y)});
    Pt L_xR = L_x(g->x_R);
    Iv dot_L_PR = pt_dot((Pt){iv_sub(g->P_L.x, g->P_R.x), iv_sub(g->P_L.y, g->P_R.y)},
                         (Pt){iv_sub(g->P_R.x, L_xR.x), iv_sub(g->P_R.y, L_xR.y)});
    if (dot_N_PL.lo <= 0 || dot_L_PR.lo <= 0) {
        fprintf(stderr, "FATAL: Chord monotonicity failed\n"); exit(2);
    }

    /* Exact wedge containment for 1D Chord Reduction (U = curv_tri(P_R, P_L, V_top) subset cone(P_R, P_L)) */
    Pt V_top = X_xt_g(g, g->x_L_max, g->t_R);
    Pt N_tR  = N_t(g->t_R);
    Pt L_xL  = L_x(g->x_L_max);
    if (iv_add(iv_sq(N_tR.x), iv_sq(N_tR.y)).hi >= S_VAL ||
        iv_add(iv_sq(L_xL.x), iv_sq(L_xL.y)).hi >= S_VAL) {
        fprintf(stderr, "FATAL: Origin not strictly inside D(N(t_R),1) cap D(L(x_L_max),1)\n"); exit(2);
    }
    Iv cr_RL = iv_sub(iv_mul(g->P_R.x, g->P_L.y), iv_mul(g->P_R.y, g->P_L.x));
    Iv cr_RV = iv_sub(iv_mul(g->P_R.x, V_top.y),  iv_mul(g->P_R.y, V_top.x));
    Iv cr_VL = iv_sub(iv_mul(V_top.x,  g->P_L.y), iv_mul(V_top.y,  g->P_L.x));
    if (cr_RL.hi >= 0 || cr_RV.hi >= 0 || cr_VL.hi >= 0) {
        fprintf(stderr, "FATAL: V_top not strictly inside cone(P_R, P_L)\n"); exit(2);
    }
    Iv s_V = iv_sub(iv_mul(ax, iv_sub(V_top.y, g->P_R.y)), iv_mul(ay, iv_sub(V_top.x, g->P_R.x)));
    Iv s_O = iv_sub(iv_mul(ax, iv_neg(g->P_R.y)),          iv_mul(ay, iv_neg(g->P_R.x)));
    if (!((s_V.lo > 0 && s_O.hi < 0) || (s_V.hi < 0 && s_O.lo > 0))) {
        fprintf(stderr, "FATAL: V_top and Origin not separated by chord P_R--P_L\n"); exit(2);
    }

    /* Exact circular-arc staircase area proof (M1 = 1024, ZERO discretization error!) */
    enum { M1 = 1024 };
    static Pt p1_P[M1 + 1], p1_Q[M1 + 1];
    static Iv p1_x[M1 + 1], p1_t[M1 + 1], p1_xQ[M1 + 1], p1_tQ[M1 + 1];
    for (int k = 0; k <= M1; k++) {
        Iv u_iv = iv_from_frac((i128)lam_n * M1 + (i128)(lam_d - lam_n) * k, (i128)lam_d * M1);
        Iv omu  = iv_sub(IV_ONE, u_iv);
        Pt pr = { iv_add(iv_mul(omu, X_00.x), iv_mul(u_iv, T_tan.x)),
                  iv_add(iv_mul(omu, X_00.y), iv_mul(u_iv, T_tan.y)) };
        Iv xv, tv, xQv;
        if (k == M1) {
            Iv dummy;
            inv_xt(pr, &dummy, &tv);
            xv = x_pth;
            xQv = x_mth;
        } else {
            inv_xt(pr, &xv, &tv);
            xQv = dual_x(xv);
        }
        Iv tQv = iv_neg(tv);
        p1_P[k] = pr; p1_x[k] = xv; p1_t[k] = tv;
        p1_xQ[k] = xQv; p1_tQ[k] = tQv;
        p1_Q[k] = X_xt_g(g, xQv, tQv);
    }

    for (int k = 0; k < M1; k++) {
        Pt Pk = p1_P[k], Pk1 = p1_P[k + 1];
        Pt Nk = N_t(p1_t[k]), Nk1 = N_t(p1_t[k + 1]);
        Pt Lk = L_x(p1_x[k]), Lk1 = L_x(p1_x[k + 1]);
        if (!(p1_t[k].hi < p1_t[k + 1].lo && p1_x[k + 1].hi < p1_x[k].lo)) {
            fprintf(stderr, "FATAL: staircase strict ordering failed at %d\n", k); exit(2);
        }
        Iv dN = pt_dot((Pt){iv_sub(Pk1.x, Pk.x), iv_sub(Pk1.y, Pk.y)},
                       (Pt){iv_sub(Pk.x, Nk.x), iv_sub(Pk.y, Nk.y)});
        if (dN.lo <= 0 || pt_dist2(Pk, Nk1).hi >= S_VAL || pt_dist2(Pk1, Lk).hi >= S_VAL) {
            fprintf(stderr, "FATAL: staircase quadratic check failed at %d\n", k); exit(2);
        }
        if (k < M1 - 1) {
            Iv dL = pt_dot((Pt){iv_sub(Pk.x, Pk1.x), iv_sub(Pk.y, Pk1.y)},
                           (Pt){iv_sub(Pk1.x, Lk1.x), iv_sub(Pk1.y, Lk1.y)});
            if (dL.lo <= 0) {
                fprintf(stderr, "FATAL: staircase x-monotonicity failed at %d\n", k); exit(2);
            }
        }
    }

    Pt o_ref = { iv_from_frac(-31, 100), iv_from_frac(-45, 100) };
    Iv g_fixed = exact_arc_green_shifted(L_pth, X_pp, T_tan, o_ref);
    g_fixed = iv_add(g_fixed, seg_green_shifted(T_tan, g->P_R, o_ref));
    g_fixed = iv_add(g_fixed, seg_green_shifted(g->P_R, g->P_L, o_ref));
    g_fixed = iv_add(g_fixed, exact_arc_green_shifted(L_x(x_mth), p1_Q[M1], X_tt, o_ref));
    g_fixed = iv_add(g_fixed, exact_arc_green_shifted(N_t(tau), X_tt, X_pp, o_ref));

    Iv g_V = IV_ZERO, g_W = IV_ZERO;
    for (int k = 0; k < M1; k++) {
        Pt Vk = X_xt_g(g, p1_xQ[k + 1], p1_tQ[k]);
        Pt Wk = X_xt_g(g, p1_xQ[k], p1_tQ[k + 1]);
        g_V = iv_add(g_V, iv_add(exact_arc_green_shifted(N_t(p1_tQ[k]), p1_Q[k], Vk, o_ref),
                                 exact_arc_green_shifted(L_x(p1_xQ[k + 1]), Vk, p1_Q[k + 1], o_ref)));
        g_W = iv_add(g_W, iv_add(exact_arc_green_shifted(L_x(p1_xQ[k]), p1_Q[k], Wk, o_ref),
                                 exact_arc_green_shifted(N_t(p1_tQ[k + 1]), Wk, p1_Q[k + 1], o_ref)));
    }
    g->area_AH_lo = iv_abs(iv_add(g_fixed, g_V));
    g->area_AH_hi = iv_abs(iv_add(g_fixed, g_W));
    if (g->area_AH_lo.hi >= g->area_AH_hi.lo) {
        fprintf(stderr, "FATAL: staircase lo >= hi\n"); exit(2);
    }
    Iv ah_encl = { g->area_AH_lo.lo, g->area_AH_hi.hi };
    g->area_Omega_cert = iv_sub(iv_sub(g->area_S, g->area_EH), ah_encl);
}

/* ============================================================================
 * 5. ZERO-FLOAT EXACT 5D CERTIFICATE TREE VERIFIER
 * ============================================================================ */

#define N_GRID 720
#define HALF_N 360
#define K60 120

typedef struct {
    const Geom *g;
    Iv DPHI, sin_DPHI, inv_sin_DPHI, pi3, pi23;
    Iv cphi[N_GRID], sphi[N_GRID];
    int64_t cm[N_GRID], sm[N_GRID];
    Iv sin_d[HALF_N];
    int64_t h_P_hi[N_GRID];
    Iv hp_angs[4];
    Pt hp_ns[4];
    Pt nh3[3];
    /* Precomputed upper-bound convex-combination weights w_hi[d12][step] = ceil(sin(step*DPHI)/sin(d12*DPHI)) */
    int64_t w_hi[HALF_N][HALF_N];
} Verifier;

static void init_verifier(Verifier *v, const Geom *g) {
    v->g = g;
    v->DPHI = iv_div_int(TWO_PI_IV, N_GRID);
    for (int i = 0; i < N_GRID; i++) {
        iv_sin_cos(iv_mul_int(v->DPHI, i), &v->sphi[i], &v->cphi[i]);
        v->cm[i] = rshift_floor((i128)v->cphi[i].lo + v->cphi[i].hi, 1);
        v->sm[i] = rshift_floor((i128)v->sphi[i].lo + v->sphi[i].hi, 1);
    }
    v->sin_d[0] = IV_ZERO;
    for (int d = 1; d < HALF_N; d++) {
        v->sin_d[d] = iv_sin(iv_mul_int(v->DPHI, d));
    }
    v->sin_DPHI = v->sin_d[1];
    v->inv_sin_DPHI = iv_div(IV_ONE, v->sin_DPHI);

    for (int d12 = 2; d12 < HALF_N; d12++) {
        for (int step = 1; step < d12; step++) {
            v->w_hi[d12][step] = iv_div(v->sin_d[step], v->sin_d[d12]).hi;
        }
    }

    for (int i = 0; i < N_GRID; i++) {
        int64_t m = -INF_SENTINEL;
        Pt ni = {v->cphi[i], v->sphi[i]};
        for (int j = 0; j < 8; j++) {
            int64_t val = pt_dot(g->Pv[j], ni).hi;
            if (val > m) m = val;
        }
        v->h_P_hi[i] = m;
    }

    Iv pi6 = iv_div_int(PI_IV, 6);
    Iv pi56 = iv_mul_int(pi6, 5);
    v->hp_angs[0] = iv_add(iv_neg(pi6), g->sigma_rad);
    v->hp_angs[1] = iv_add(iv_neg(pi56), g->sigma_rad);
    v->hp_angs[2] = iv_neg(pi56);
    v->hp_angs[3] = iv_sub(iv_neg(pi6), g->sigma_rad);
    v->hp_ns[0] = g->n_C;
    v->hp_ns[1] = g->n_E;
    v->hp_ns[2] = g->n_E0;
    v->hp_ns[3] = g->n_Cp;

    Iv s3h = iv_half(SQRT3_IV);
    v->nh3[0] = (Pt){IV_ONE, IV_ZERO};
    v->nh3[1] = (Pt){IV_HALF, s3h};
    v->nh3[2] = (Pt){iv_neg(IV_HALF), s3h};
    v->pi3  = iv_div_int(PI_IV, 3);
    v->pi23 = iv_mul_int(v->pi3, 2);
}

static int64_t hmax_at_upper(const Verifier *v, const int64_t *hm_hi, Iv psi) {
    int64_t p0 = psi.lo, p1 = psi.hi;
    int64_t tp_lo = TWO_PI_IV.lo, tp_hi = TWO_PI_IV.hi;
    while (p0 < 0) { p0 += tp_lo; p1 += tp_hi; }
    while (p0 >= tp_hi) { p0 -= tp_hi; p1 -= tp_lo; }
    if (p0 < 0) p0 = 0;
    int i_lo = (int)(p0 / v->DPHI.hi);
    int i_hi = (int)(p1 / v->DPHI.lo);
    int64_t best = -INF_SENTINEL;
    for (int i = i_lo; i <= i_hi; i++) {
        int im = i % N_GRID;
        int i1 = (im + 1) % N_GRID;
        Iv phi_i  = iv_mul_int(v->DPHI, i);
        Iv phi_i1 = iv_mul_int(v->DPHI, i + 1);
        int64_t ca = p0 > phi_i.lo  ? p0 : phi_i.lo;
        int64_t cb = p1 < phi_i1.hi ? p1 : phi_i1.hi;
        if (ca > cb) continue;
        Iv d1 = { ca > phi_i.hi  ? ca - phi_i.hi  : 0, cb > phi_i.lo  ? cb - phi_i.lo  : 0 };
        Iv d2 = { phi_i1.lo > cb ? phi_i1.lo - cb : 0, phi_i1.hi > ca ? phi_i1.hi - ca : 0 };
        Iv l1 = iv_mul(iv_sin_small_pos(d2), v->inv_sin_DPHI);
        Iv l2 = iv_mul(iv_sin_small_pos(d1), v->inv_sin_DPHI);
        int64_t H1 = hm_hi[im], H2 = hm_hi[i1];
        i128 v1 = (H1 >= 0) ? (i128)l1.hi * H1 : (i128)l1.lo * H1;
        i128 v2 = (H2 >= 0) ? (i128)l2.hi * H2 : (i128)l2.lo * H2;
        int64_t up = rshift_ceil(v1 + v2, BITS);
        if (up > best) best = up;
    }
    return best;
}

static int64_t hmax_interval_upper(const Verifier *v, const int64_t *hm_hi, Iv psi_a, Iv psi_b) {
    Iv d_iv = iv_sub(psi_b, psi_a);
    if (d_iv.hi <= 0) return hmax_at_upper(v, hm_hi, iv_hull(psi_a, psi_b));
    Iv pa = psi_a, pb = psi_b;
    while (pa.lo < 0) { pa = iv_add(pa, TWO_PI_IV); pb = iv_add(pb, TWO_PI_IV); }
    while (pa.lo >= TWO_PI_IV.hi) { pa = iv_sub(pa, TWO_PI_IV); pb = iv_sub(pb, TWO_PI_IV); }
    int ia = (int)(pa.lo / v->DPHI.hi);
    Iv grid_pt = iv_mul_int(v->DPHI, ia + 1);
    if (grid_pt.lo > pa.hi && grid_pt.hi < pb.lo) {
        int64_t v1 = hmax_interval_upper(v, hm_hi, pa, grid_pt);
        int64_t v2 = hmax_interval_upper(v, hm_hi, grid_pt, pb);
        return v1 > v2 ? v1 : v2;
    }
    int64_t Ha = hmax_at_upper(v, hm_hi, pa);
    int64_t Hb = hmax_at_upper(v, hm_hi, pb);
    int64_t mH = Ha > Hb ? Ha : Hb;
    if (mH <= 0) return mH;
    int64_t hd_hi = (d_iv.hi + 1) >> 1;
    int64_t cos_lo = iv_cos_small_pos_lo(hd_hi);
    return iv_div((Iv){mH, mH}, (Iv){cos_lo, S_VAL}).hi;
}

static inline int64_t hmin_interval_lower(const Verifier *v, const int64_t *hm_hi, Iv psi_a, Iv psi_b) {
    return S_VAL - hmax_interval_upper(v, hm_hi, iv_add(psi_a, PI_IV), iv_add(psi_b, PI_IV));
}

static void sound_tighten_hmax(const Verifier *v, int64_t *hm_hi) {
    int dq[N_GRID + 4];
    int head = 0, tail = 0;
    const int64_t *cm = v->cm, *sm = v->sm;
    const int64_t det_thr = S_VAL >> 20;
    const int64_t eps_h   = S_VAL >> 36;

    for (int i = 0; i < N_GRID; i++) {
        int64_t c = cm[i], s = sm[i], hi = hm_hi[i];
        while (tail - head >= 2) {
            int i1 = dq[tail - 2], i2 = dq[tail - 1];
            int64_t det = rshift_floor((i128)cm[i1] * sm[i2] - (i128)sm[i1] * cm[i2], BITS);
            if (det <= det_thr) break;
            i128 px = ((i128)hm_hi[i1] * sm[i2] - (i128)hm_hi[i2] * sm[i1]) / det;
            i128 py = ((i128)cm[i1] * hm_hi[i2] - (i128)cm[i2] * hm_hi[i1]) / det;
            if (rshift_floor(px * c + py * s, BITS) > hi + eps_h) tail--;
            else break;
        }
        dq[tail++] = i;
    }
    int changed = 1;
    while (changed && tail - head >= 3) {
        changed = 0;
        {
            int i1 = dq[tail - 2], i2 = dq[tail - 1], f = dq[head];
            int64_t det = rshift_floor((i128)cm[i1] * sm[i2] - (i128)sm[i1] * cm[i2], BITS);
            if (det > det_thr) {
                i128 px = ((i128)hm_hi[i1] * sm[i2] - (i128)hm_hi[i2] * sm[i1]) / det;
                i128 py = ((i128)cm[i1] * hm_hi[i2] - (i128)cm[i2] * hm_hi[i1]) / det;
                if (rshift_floor(px * cm[f] + py * sm[f], BITS) > hm_hi[f] + eps_h) {
                    tail--; changed = 1; continue;
                }
            }
        }
        {
            int i1 = dq[head], i2 = dq[head + 1], b = dq[tail - 1];
            int64_t det = rshift_floor((i128)cm[i1] * sm[i2] - (i128)sm[i1] * cm[i2], BITS);
            if (det > det_thr) {
                i128 px = ((i128)hm_hi[i1] * sm[i2] - (i128)hm_hi[i2] * sm[i1]) / det;
                i128 py = ((i128)cm[i1] * hm_hi[i2] - (i128)cm[i2] * hm_hi[i1]) / det;
                if (rshift_floor(px * cm[b] + py * sm[b], BITS) > hm_hi[b] + eps_h) {
                    head++; changed = 1;
                }
            }
        }
    }

    int m = tail - head;
    if (m < 3) return;
    int64_t new_hm[N_GRID];
    memcpy(new_hm, hm_hi, sizeof(new_hm));
    for (int k = 0; k < m; k++) {
        int i1 = dq[head + k];
        int i2 = dq[head + ((k + 1) % m)];
        int d12 = (i2 - i1 + N_GRID) % N_GRID;
        if (d12 <= 1 || d12 >= HALF_N) continue;
        Iv s12 = v->sin_d[d12];
        if (s12.lo <= 0) continue;
        int64_t H1 = hm_hi[i1], H2 = hm_hi[i2];
        if (H1 >= 0 && H2 >= 0) {
            for (int step = 1; step < d12; step++) {
                int i = (i1 + step) % N_GRID;
                i128 num = (i128)v->w_hi[d12][d12 - step] * H1 + (i128)v->w_hi[d12][step] * H2;
                int64_t up = rshift_ceil(num, BITS);
                if (up < new_hm[i]) new_hm[i] = up;
            }
        } else {
            for (int step = 1; step < d12; step++) {
                int i = (i1 + step) % N_GRID;
                int64_t t1 = iv_mul(v->sin_d[d12 - step], (Iv){H1, H1}).hi;
                int64_t t2 = iv_mul(v->sin_d[step], (Iv){H2, H2}).hi;
                int64_t sum = t1 + t2;
                int64_t up = iv_div((Iv){sum, sum}, s12).hi;
                if (up < new_hm[i]) new_hm[i] = up;
            }
        }
    }
    memcpy(hm_hi, new_hm, sizeof(new_hm));
}

static int64_t exact_bound_at_root(const Verifier *v, const int64_t *hm_hi, int hp_idx,
                                   Iv b1, Iv b2, Iv h0, Iv h60, Iv h120) {
    Iv ang = v->hp_angs[hp_idx];
    Pt n = v->hp_ns[hp_idx];
    Iv ny_s3 = iv_mul(n.y, INV_SQRT3_IV);
    int64_t h_ang_up = hmax_interval_upper(v, hm_hi, iv_sub(ang, b2), iv_sub(ang, b1));

    int64_t mus[4] = {
        rshift_floor((i128)n.x.lo + n.x.hi, 1),
        -rshift_floor((i128)ny_s3.lo + ny_s3.hi, 1),
        rshift_floor((i128)ny_s3.lo + ny_s3.hi, 1),
        0
    };
    Iv hs[3] = {h0, h60, h120};
    int64_t best = INF_SENTINEL;

    for (int m = 0; m < 4; m++) {
        Iv mu = {mus[m], mus[m]};
        Iv c0 = iv_sub(iv_sub(iv_add(iv_half(n.x), ny_s3), iv_half(mu)), IV_HALF);
        Iv w0   = iv_sub(mu, n.x);
        Iv w60  = iv_sub(iv_neg(mu), ny_s3);
        Iv w120 = iv_sub(mu, ny_s3);
        int64_t up = h_ang_up + c0.hi + iv_mul(w0, h0).hi + iv_mul(w60, h60).hi + iv_mul(w120, h120).hi;
        if (up < best) best = up;
    }
    if (best < 0) return best;

    /* Generalized beta-cancellation */
    static const int nums[2] = {2, 3}, dens[2] = {5, 4};
    for (int m = 0; m < 3; m++) {
        Iv mu = {mus[m], mus[m]};
        Iv c0 = iv_sub(iv_sub(iv_add(iv_half(n.x), ny_s3), iv_half(mu)), IV_HALF);
        Iv ws[3] = { iv_sub(mu, n.x), iv_sub(iv_neg(mu), ny_s3), iv_sub(mu, ny_s3) };
        for (int j = 0; j < 3; j++) {
            Iv wj = ws[j];
            if (wj.lo <= 0 && wj.hi >= 0) continue;
            int is_pos = wj.lo > 0;
            int64_t wj_abs_lo = is_pos ? wj.lo : -wj.hi;
            if (wj_abs_lo < (S_VAL >> 2)) continue;
            Pt nhj = v->nh3[j];
            int64_t dot_lo = pt_dot(n, nhj).lo * (is_pos ? 1 : -1);
            if (dot_lo >= -(S_VAL / 4)) continue;
            for (int f = 0; f < 2; f++) {
                int64_t beta_pt = (int64_t)(((i128)wj_abs_lo * nums[f]) / dens[f]);
                Iv beta = {beta_pt, beta_pt};
                Iv wx, wy, w_rem, c_adj;
                if (is_pos) {
                    wx = iv_add(n.x, iv_mul(beta, nhj.x));
                    wy = iv_add(n.y, iv_mul(beta, nhj.y));
                    w_rem = iv_sub(wj, beta);
                    c_adj = iv_add(c0, beta);
                } else {
                    wx = iv_sub(n.x, iv_mul(beta, nhj.x));
                    wy = iv_sub(n.y, iv_mul(beta, nhj.y));
                    w_rem = iv_add(wj, beta);
                    c_adj = c0;
                }
                Iv wnorm = iv_sqrt(iv_add(iv_sq(wx), iv_sq(wy)));
                if (wnorm.lo < (S_VAL >> 16)) continue;
                Iv wang = iv_atan2(wy, wx);
                int64_t h_w = hmax_interval_upper(v, hm_hi, iv_sub(wang, b2), iv_sub(wang, b1));
                int64_t up = iv_mul(wnorm, (Iv){h_w, h_w}).hi + c_adj.hi;
                for (int r = 0; r < 3; r++) {
                    Iv wr = (r == j) ? w_rem : ws[r];
                    up += iv_mul(wr, hs[r]).hi;
                }
                if (up < best) best = up;
                if (best < 0) return best;
            }
        }
    }
    return best;
}

typedef struct {
    Frac lo[5], hi[5]; /* 0:t, 1:x1, 2:x2, 3:u1, 4:u2 */
} Box5;

static inline Frac frac_mid(Frac a, Frac b) {
    /* Every coordinate in a dimension shares the same base_den * 2^k, so align by << 1! */
    while (a.den < b.den) { a.num <<= 1; a.den <<= 1; }
    while (b.den < a.den) { b.num <<= 1; b.den <<= 1; }
    i128 s = a.num + b.num;
    if ((s & 1) == 0) return (Frac){ s >> 1, a.den };
    return (Frac){ s, a.den << 1 };
}

static inline Iv frac_to_iv(Frac f) { return iv_from_frac(f.num, f.den); }

static inline Pt pt_chord(const Geom *g, Frac u_f) {
    Iv u = frac_to_iv(u_f);
    Iv dx = iv_sub(g->P_L.x, g->P_R.x);
    Iv dy = iv_sub(g->P_L.y, g->P_R.y);
    return (Pt){ iv_add(g->P_R.x, iv_mul(u, dx)), iv_add(g->P_R.y, iv_mul(u, dy)) };
}

static int check_cs_sep(Pt A, Pt B, Pt C, Pt D, int64_t wx, int64_t wy, int64_t wden) {
    if (wden <= 0) return 0;
    Pt w = { iv_from_frac(wx, wden), iv_from_frac(wy, wden) };
    int64_t a0 = pt_dot(A, w).lo, b0 = pt_dot(B, w).lo;
    int64_t c1 = pt_dot(C, w).hi, d1 = pt_dot(D, w).hi;
    int64_t minAB = a0 < b0 ? a0 : b0;
    int64_t maxCD = c1 > d1 ? c1 : d1;
    int64_t gap = minAB - maxCD;
    if (gap <= 0) return 0;
    Iv w2 = iv_add(iv_sq(w.x), iv_sq(w.y));
    int64_t gap2_lo = rshift_floor((i128)gap * gap, BITS);
    return gap2_lo > w2.hi;
}

static void build_h_bounds(const Verifier *v, const Box5 *b, int64_t *hm_hi, int64_t *hl_lo) {
    const Geom *g = v->g;
    Pt N0 = N_t(frac_to_iv(b->lo[0])), N1 = N_t(frac_to_iv(b->hi[0]));
    Pt L1a = L_x(frac_to_iv(b->lo[1])), L1b = L_x(frac_to_iv(b->hi[1]));
    Pt K2a = K_x(frac_to_iv(b->lo[2])), K2b = K_x(frac_to_iv(b->hi[2]));
    Pt P1a = pt_chord(g, b->lo[3]), P1b = pt_chord(g, b->hi[3]);
    Pt P2a = pt_chord(g, b->lo[4]), P2b = pt_chord(g, b->hi[4]);

    Pt gN0 = fr_loc_g(g, N0), gN1 = fr_loc_g(g, N1);
    Pt gL1a = fr_loc_g(g, L1a), gL1b = fr_loc_g(g, L1b);
    Pt gK2a = fr_loc_g(g, K2a), gK2b = fr_loc_g(g, K2b);
    Pt gP1a = fr_loc_g(g, P1a), gP1b = fr_loc_g(g, P1b);
    Pt gQ2a = fr_loc_g(g, (Pt){iv_neg(P2a.x), P2a.y});
    Pt gQ2b = fr_loc_g(g, (Pt){iv_neg(P2b.x), P2b.y});

    Pt segA[8] = {
        gN0, {iv_add(gN0.x, g->n_AB.x), iv_add(gN0.y, g->n_AB.y)},
        gL1a, {iv_add(gL1a.x, g->n_FA.x), iv_add(gL1a.y, g->n_FA.y)},
        gK2a, {iv_add(gK2a.x, g->n_BC.x), iv_add(gK2a.y, g->n_BC.y)},
        gP1a, gQ2a
    };
    Pt segB[8] = {
        gN1, {iv_add(gN1.x, g->n_AB.x), iv_add(gN1.y, g->n_AB.y)},
        gL1b, {iv_add(gL1b.x, g->n_FA.x), iv_add(gL1b.y, g->n_FA.y)},
        gK2b, {iv_add(gK2b.x, g->n_BC.x), iv_add(gK2b.y, g->n_BC.y)},
        gP1b, gQ2b
    };

    for (int i = 0; i < N_GRID; i++) {
        Pt ni = {v->cphi[i], v->sphi[i]};
        int64_t hm = v->h_P_hi[i];
        int64_t hl = -INF_SENTINEL;
        for (int s = 0; s < 8; s++) {
            Iv d0 = pt_dot(segA[s], ni);
            Iv d1 = pt_dot(segB[s], ni);
            int64_t up = (d0.hi > d1.hi ? d0.hi : d1.hi) + S_VAL;
            int64_t lo = (d0.lo < d1.lo ? d0.lo : d1.lo);
            if (up < hm) hm = up;
            if (lo > hl) hl = lo;
        }
        hm_hi[i] = hm;
        hl_lo[i] = hl;
    }
    for (int it = 0; it < 3; it++) {
        sound_tighten_hmax(v, hm_hi);
        for (int i = 0; i < N_GRID; i++) {
            int opp = (i + HALF_N) % N_GRID;
            int64_t nl = S_VAL - hm_hi[opp];
            if (nl > hl_lo[i]) hl_lo[i] = nl;
            int64_t nh = S_VAL - hl_lo[opp];
            if (nh < hm_hi[i]) hm_hi[i] = nh;
        }
    }
}

typedef struct {
    int nodes, splits, empty, ivt;
    int empty_reasons[6];
    int64_t worst_ivt_margin;
    int64_t min_sign_margin;
    char err[256];
} VerifyStats;

static int verify_tree_lines(const Verifier *v, char *const *lines, int n_lines, VerifyStats *st) {
    memset(st, 0, sizeof(*st));
    st->worst_ivt_margin = -INF_SENTINEL;
    st->min_sign_margin  =  INF_SENTINEL;
    if (n_lines < 9) { snprintf(st->err, sizeof(st->err), "Truncated header"); return 0; }

    char key[64], val1[64];
    long long p1, p2;
    if (sscanf(lines[0], "%63s %63s", key, val1) != 2 || strcmp(key, "MAGIC") != 0 || strcmp(val1, "LEBESGUE_13B_UB_V1") != 0) {
        snprintf(st->err, sizeof(st->err), "Bad MAGIC header"); return 0;
    }
    if (sscanf(lines[1], "%63s %lld %lld", key, &p1, &p2) != 3 || strcmp(key, "SIGMA_PYTHAG") != 0 || p1 != 1 || p2 != 74) {
        snprintf(st->err, sizeof(st->err), "Bad SIGMA_PYTHAG"); return 0;
    }
    if (sscanf(lines[2], "%63s %lld %lld", key, &p1, &p2) != 3 || strcmp(key, "LAMBDA_R") != 0 || p1 != 27 || p2 != 100) {
        snprintf(st->err, sizeof(st->err), "Bad LAMBDA_R"); return 0;
    }
    if (sscanf(lines[3], "%63s %lld", key, &p1) != 2 || strcmp(key, "N_GRID") != 0 || p1 != N_GRID) {
        snprintf(st->err, sizeof(st->err), "Bad N_GRID"); return 0;
    }
    long long tu_n, tu_d, xl_n, xl_d, xh_n, xh_d, exp_nodes;
    if (sscanf(lines[4], "%63s %lld %lld", key, &tu_n, &tu_d) != 3 || strcmp(key, "ROOT_T_UPPER") != 0 || tu_d <= 0) {
        snprintf(st->err, sizeof(st->err), "Bad ROOT_T_UPPER"); return 0;
    }
    if (sscanf(lines[5], "%63s %lld %lld", key, &xl_n, &xl_d) != 3 || strcmp(key, "ROOT_X_LOWER") != 0 || xl_d <= 0) {
        snprintf(st->err, sizeof(st->err), "Bad ROOT_X_LOWER"); return 0;
    }
    if (sscanf(lines[6], "%63s %lld %lld", key, &xh_n, &xh_d) != 3 || strcmp(key, "ROOT_X_UPPER") != 0 || xh_d <= 0) {
        snprintf(st->err, sizeof(st->err), "Bad ROOT_X_UPPER"); return 0;
    }
    if (sscanf(lines[7], "%63s %lld", key, &exp_nodes) != 2 || strcmp(key, "TOTAL_NODES") != 0) {
        snprintf(st->err, sizeof(st->err), "Bad TOTAL_NODES"); return 0;
    }

    /* Strict root-box containment checks */
    Iv tu_iv = iv_from_frac(tu_n, tu_d);
    Iv xl_iv = iv_from_frac(xl_n, xl_d);
    Iv xh_iv = iv_from_frac(xh_n, xh_d);
    if (!(v->g->t_R.hi < tu_iv.lo))     { snprintf(st->err, sizeof(st->err), "ROOT_T_UPPER fails to enclose t_R"); return 0; }
    if (!(xl_iv.hi < v->g->x_R.lo))     { snprintf(st->err, sizeof(st->err), "ROOT_X_LOWER fails to lie below x_R"); return 0; }
    if (!(v->g->x_L_max.hi < xh_iv.lo)) { snprintf(st->err, sizeof(st->err), "ROOT_X_UPPER fails to enclose x_L_max"); return 0; }

    Box5 stack[256];
    int sp = 0;
    stack[sp++] = (Box5){
        .lo = { {0, tu_d}, {xl_n, xl_d}, {xl_n, xl_d}, {0, 1}, {0, 1} },
        .hi = { {tu_n, tu_d}, {xh_n, xh_d}, {xh_n, xh_d}, {1, 1}, {1, 1} }
    };

    int idx = 8;
    while (sp > 0) {
        if (idx >= n_lines) { snprintf(st->err, sizeof(st->err), "Unexpected EOF in tree"); return 0; }
        Box5 box = stack[--sp];
        const char *ln = lines[idx++];
        st->nodes++;

        if (ln[0] == 'S' && ln[1] == ' ') {
            int dim = atoi(ln + 2);
            if (dim < 0 || dim > 4) { snprintf(st->err, sizeof(st->err), "Bad split dim %d", dim); return 0; }
            if (sp + 2 > 256) { snprintf(st->err, sizeof(st->err), "Stack overflow"); return 0; }
            st->splits++;
            Box5 L = box, R = box;
            Frac mid = frac_mid(box.lo[dim], box.hi[dim]);
            L.hi[dim] = mid;
            R.lo[dim] = mid;
            stack[sp++] = R;
            stack[sp++] = L;
        } else if (ln[0] == 'E' && ln[1] == ' ') {
            int reason = -1;
            long long wx = 0, wy = 0, wden = 0;
            int ntok = sscanf(ln + 2, "%d %lld %lld %lld", &reason, &wx, &wy, &wden);
            if (ntok < 1 || reason < 0 || reason > 5) { snprintf(st->err, sizeof(st->err), "Bad E line"); return 0; }
            st->empty++;
            st->empty_reasons[reason]++;
            if (reason == 0) {
                Iv x1a = frac_to_iv(box.lo[1]), x1b = frac_to_iv(box.hi[1]);
                Iv x2a = frac_to_iv(box.lo[2]), x2b = frac_to_iv(box.hi[2]);
                if (!(2 * x1a.lo > x2b.hi && 2 * x2a.lo > x1b.hi)) {
                    snprintf(st->err, sizeof(st->err), "E 0 monotonicity failed"); return 0;
                }
                Iv d2 = iv_mul_int(iv_add(iv_sub(iv_sq(x1a), iv_mul(x1a, x2a)), iv_sq(x2a)), 4);
                if (!(d2.lo > S_VAL)) {
                    snprintf(st->err, sizeof(st->err), "E 0 diameter <= 1"); return 0;
                }
            } else if (reason >= 1 && reason <= 4) {
                if (ntok != 4) { snprintf(st->err, sizeof(st->err), "Bad E 1..4 tokens"); return 0; }
                int ok = 0;
                if (reason == 1) {
                    ok = check_cs_sep(N_t(frac_to_iv(box.lo[0])), N_t(frac_to_iv(box.hi[0])),
                                      pt_chord(v->g, box.lo[3]), pt_chord(v->g, box.hi[3]), wx, wy, wden);
                } else if (reason == 2) {
                    ok = check_cs_sep(L_x(frac_to_iv(box.lo[1])), L_x(frac_to_iv(box.hi[1])),
                                      pt_chord(v->g, box.lo[3]), pt_chord(v->g, box.hi[3]), wx, wy, wden);
                } else if (reason == 3) {
                    Frac mt1 = {-box.hi[0].num, box.hi[0].den};
                    Frac mt0 = {-box.lo[0].num, box.lo[0].den};
                    ok = check_cs_sep(N_t(frac_to_iv(mt1)), N_t(frac_to_iv(mt0)),
                                      pt_chord(v->g, box.lo[4]), pt_chord(v->g, box.hi[4]), wx, wy, wden);
                } else {
                    ok = check_cs_sep(L_x(frac_to_iv(box.lo[2])), L_x(frac_to_iv(box.hi[2])),
                                      pt_chord(v->g, box.lo[4]), pt_chord(v->g, box.hi[4]), wx, wy, wden);
                }
                if (!ok) { snprintf(st->err, sizeof(st->err), "Cauchy-Schwarz E %d failed", reason); return 0; }
            } else {
                int widx = (int)wx;
                if (ntok < 2 || widx < 0 || widx >= N_GRID) { snprintf(st->err, sizeof(st->err), "Bad E 5"); return 0; }
                int64_t hm_hi[N_GRID], hl_lo[N_GRID];
                build_h_bounds(v, &box, hm_hi, hl_lo);
                if (!(hl_lo[widx] > hm_hi[widx])) { snprintf(st->err, sizeof(st->err), "E 5 failed"); return 0; }
            }
        } else if (ln[0] == 'I' && ln[1] == ' ') {
            st->ivt++;
            const char *p = ln + 2;
            char *endp = NULL;
            long kL = strtol(p, &endp, 10); p = endp;
            long kR = strtol(p, &endp, 10); p = endp;
            long sL = strtol(p, &endp, 10); p = endp;
            long nc = strtol(p, &endp, 10); p = endp;
            if (!(0 <= kL && kL < kR && kR <= K60 && nc == kR - kL && (sL == 1 || sL == -1))) {
                snprintf(st->err, sizeof(st->err), "Invalid IVT header"); return 0;
            }
            int64_t hm_hi[N_GRID], hl_lo[N_GRID];
            build_h_bounds(v, &box, hm_hi, hl_lo);

            int i0L = (N_GRID - (int)(kL % N_GRID)) % N_GRID;
            int i60L = (K60 - (int)(kL % N_GRID) + N_GRID) % N_GRID;
            int i120L = (2 * K60 - (int)(kL % N_GRID) + N_GRID) % N_GRID;
            int64_t tlL = hl_lo[i0L] - hm_hi[i60L] + hl_lo[i120L] - HALF_VAL;
            int64_t thL = hm_hi[i0L] - hl_lo[i60L] + hm_hi[i120L] - HALF_VAL;

            int i0R = (N_GRID - (int)(kR % N_GRID)) % N_GRID;
            int i60R = (K60 - (int)(kR % N_GRID) + N_GRID) % N_GRID;
            int i120R = (2 * K60 - (int)(kR % N_GRID) + N_GRID) % N_GRID;
            int64_t tlR = hl_lo[i0R] - hm_hi[i60R] + hl_lo[i120R] - HALF_VAL;
            int64_t thR = hm_hi[i0R] - hl_lo[i60R] + hm_hi[i120R] - HALF_VAL;

            int64_t sm;
            if (sL == 1) {
                if (!(tlL > 0 && thR < 0)) { snprintf(st->err, sizeof(st->err), "IVT sign (+1->-1) failed"); return 0; }
                sm = tlL < -thR ? tlL : -thR;
            } else {
                if (!(thL < 0 && tlR > 0)) { snprintf(st->err, sizeof(st->err), "IVT sign (-1->+1) failed"); return 0; }
                sm = -thL < tlR ? -thL : tlR;
            }
            if (sm < st->min_sign_margin) st->min_sign_margin = sm;

            int64_t hr_hi[N_GRID];
            for (int i = 0; i < N_GRID; i++) hr_hi[i] = hm_hi[(N_GRID - i) % N_GRID];

            for (int ci = 0; ci < nc; ci++) {
                int kk = (int)kL + ci;
                long sub = strtol(p, &endp, 10);
                if (endp == p || sub < 1 || sub > 16) { snprintf(st->err, sizeof(st->err), "Bad sub count"); return 0; }
                p = endp;
                Iv dsub = iv_div_int(v->DPHI, sub);
                Iv cell0 = iv_mul_int(v->DPHI, kk);
                for (int sidx = 0; sidx < sub; sidx++) {
                    long sh_id = strtol(p, &endp, 10);
                    if (endp == p) { snprintf(st->err, sizeof(st->err), "Missing shift_id"); return 0; }
                    p = endp;
                    Iv a1 = iv_add(cell0, iv_mul_int(dsub, sidx));
                    Iv a2 = iv_add(cell0, iv_mul_int(dsub, sidx + 1));

                    if (sh_id == -1) {
                        int64_t h0_hi   = hmax_interval_upper(v, hm_hi, iv_neg(a2), iv_neg(a1));
                        int64_t h0_lo   = hmin_interval_lower(v, hm_hi, iv_neg(a2), iv_neg(a1));
                        int64_t h60_hi  = hmax_interval_upper(v, hm_hi, iv_sub(v->pi3, a2), iv_sub(v->pi3, a1));
                        int64_t h60_lo  = hmin_interval_lower(v, hm_hi, iv_sub(v->pi3, a2), iv_sub(v->pi3, a1));
                        int64_t h120_hi = hmax_interval_upper(v, hm_hi, iv_sub(v->pi23, a2), iv_sub(v->pi23, a1));
                        int64_t h120_lo = hmin_interval_lower(v, hm_hi, iv_sub(v->pi23, a2), iv_sub(v->pi23, a1));
                        int64_t tsub_lo = h0_lo - h60_hi + h120_lo - HALF_VAL;
                        int64_t tsub_hi = h0_hi - h60_lo + h120_hi - HALF_VAL;
                        if (!(tsub_lo > 0 || tsub_hi < 0)) {
                            snprintf(st->err, sizeof(st->err), "IVT sub-interval pruning (-1) failed"); return 0;
                        }
                        continue;
                    }
                    if (sh_id < 0 || sh_id > 11) { snprintf(st->err, sizeof(st->err), "Bad shift_id"); return 0; }
                    int is_refl = (int)(sh_id / 6);
                    int sh = (int)(sh_id % 6);
                    const int64_t *hm_use = is_refl ? hr_hi : hm_hi;
                    Iv sh_ang = iv_mul_int(v->pi3, sh);
                    Iv b1 = is_refl ? iv_sub(sh_ang, a2) : iv_add(a1, sh_ang);
                    Iv b2 = is_refl ? iv_sub(sh_ang, a1) : iv_add(a2, sh_ang);

                    Iv h0   = { hmin_interval_lower(v, hm_use, iv_neg(b2), iv_neg(b1)),
                                hmax_interval_upper(v, hm_use, iv_neg(b2), iv_neg(b1)) };
                    Iv h60  = { hmin_interval_lower(v, hm_use, iv_sub(v->pi3, b2), iv_sub(v->pi3, b1)),
                                hmax_interval_upper(v, hm_use, iv_sub(v->pi3, b2), iv_sub(v->pi3, b1)) };
                    Iv h120 = { hmin_interval_lower(v, hm_use, iv_sub(v->pi23, b2), iv_sub(v->pi23, b1)),
                                hmax_interval_upper(v, hm_use, iv_sub(v->pi23, b2), iv_sub(v->pi23, b1)) };

                    for (int hp = 0; hp < 4; hp++) {
                        int64_t val = exact_bound_at_root(v, hm_use, hp, b1, b2, h0, h60, h120);
                        if (!(val < 0)) {
                            snprintf(st->err, sizeof(st->err), "IVT 4-HP check failed (kk=%d sh=%ld hp=%d)", kk, sh_id, hp);
                            return 0;
                        }
                        if (val > st->worst_ivt_margin) st->worst_ivt_margin = val;
                    }
                }
            }
            while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
            if (*p != '\0') { snprintf(st->err, sizeof(st->err), "Trailing tokens on IVT line"); return 0; }
        } else {
            snprintf(st->err, sizeof(st->err), "Unknown node kind '%c'", ln[0]);
            return 0;
        }
    }

    if (idx != n_lines) { snprintf(st->err, sizeof(st->err), "Trailing unparsed lines (%d)", n_lines - idx); return 0; }
    if (st->nodes != exp_nodes) { snprintf(st->err, sizeof(st->err), "Node count mismatch (%d != %lld)", st->nodes, exp_nodes); return 0; }
    if (st->splits + 1 != st->empty + st->ivt) { snprintf(st->err, sizeof(st->err), "Binary tree invariant failed"); return 0; }
    return 1;
}

/* ============================================================================
 * 6. 12-TEST ADVERSARIAL TAMPER SUITE
 * ============================================================================ */

static int find_first_prefix(char *const *lines, int n, const char *pref) {
    size_t len = strlen(pref);
    for (int i = 0; i < n; i++) if (strncmp(lines[i], pref, len) == 0) return i;
    return -1;
}

static void run_tamper_suite(const Verifier *v, char *const *orig, int n) {
    printf("\n=== RUNNING 12-TEST ADVERSARIAL TAMPER / NEGATIVE-CONTROL SUITE ===\n");
    int i_e2  = find_first_prefix(orig, n, "E 2 ");
    int i_ivt = find_first_prefix(orig, n, "I ");
    if (i_e2 < 0 || i_ivt < 0) { fprintf(stderr, "Missing E2/I lines\n"); exit(2); }

    char **copy = (char **)malloc((size_t)(n + 2) * sizeof(char *));
    char modbuf[1024];
    int rejected = 0;

    for (int t = 1; t <= 12; t++) {
        memcpy(copy, orig, (size_t)n * sizeof(char *));
        int m = n;
        const char *desc = "";
        if (t == 1)  { desc = "Bad MAGIC header"; copy[0] = "MAGIC FAKE_V1"; }
        if (t == 2)  { desc = "Shrink ROOT_T_UPPER below t_R"; copy[4] = "ROOT_T_UPPER 196900 10000000"; }
        if (t == 3)  { desc = "Raise ROOT_X_LOWER above x_R"; copy[5] = "ROOT_X_LOWER 4981200 10000000"; }
        if (t == 4)  { desc = "Shrink ROOT_X_UPPER below x_max"; copy[6] = "ROOT_X_UPPER 5018600 10000000"; }
        if (t == 5)  { desc = "Drop final leaf (incomplete partition)"; m = n - 1; }
        if (t == 6)  { desc = "Append spurious extra leaf"; copy[m++] = "E 0"; }
        if (t == 7)  { desc = "Corrupt TOTAL_NODES count"; copy[7] = "TOTAL_NODES 100"; }
        if (t == 8)  {
            desc = "Flip Cauchy-Schwarz vector sign (E 2)";
            long long wx, wy, wd;
            sscanf(orig[i_e2] + 4, "%lld %lld %lld", &wx, &wy, &wd);
            snprintf(modbuf, sizeof(modbuf), "E 2 %lld %lld %lld", -wx, -wy, wd);
            copy[i_e2] = modbuf;
        }
        if (t == 9)  { desc = "Forge E 0 on feasible IVT box"; copy[i_ivt] = "E 0"; }
        if (t == 10) {
            desc = "Flip IVT endpoint sign sL";
            long kL, kR, sL, nc;
            int off = 0;
            sscanf(orig[i_ivt] + 2, "%ld %ld %ld %ld%n", &kL, &kR, &sL, &nc, &off);
            snprintf(modbuf, sizeof(modbuf), "I %ld %ld %ld %ld%s", kL, kR, -sL, nc, orig[i_ivt] + 2 + off);
            copy[i_ivt] = modbuf;
        }
        if (t == 11) {
            desc = "Corrupt IVT D6 shift to failing shift 0";
            const char *p = orig[i_ivt] + 2;
            char *ep = NULL;
            long kL = strtol(p, &ep, 10); p = ep;
            long kR = strtol(p, &ep, 10); p = ep;
            long sL = strtol(p, &ep, 10); p = ep;
            long nc = strtol(p, &ep, 10); p = ep;
            int w = snprintf(modbuf, sizeof(modbuf), "I %ld %ld %ld %ld", kL, kR, sL, nc);
            for (int ci = 0; ci < nc; ci++) {
                long sub = strtol(p, &ep, 10); p = ep;
                w += snprintf(modbuf + w, sizeof(modbuf) - (size_t)w, " %ld", sub);
                for (int si = 0; si < sub; si++) {
                    long sh = strtol(p, &ep, 10); p = ep;
                    w += snprintf(modbuf + w, sizeof(modbuf) - (size_t)w, " %ld", sh >= 0 ? 0L : -1L);
                }
            }
            copy[i_ivt] = modbuf;
        }
        if (t == 12) {
            desc = "Forge fake sub-interval pruning (-1) across root";
            const char *p = orig[i_ivt] + 2;
            char *ep = NULL;
            long kL = strtol(p, &ep, 10); p = ep;
            long kR = strtol(p, &ep, 10); p = ep;
            long sL = strtol(p, &ep, 10); p = ep;
            long nc = strtol(p, &ep, 10); p = ep;
            int w = snprintf(modbuf, sizeof(modbuf), "I %ld %ld %ld %ld", kL, kR, sL, nc);
            for (int ci = 0; ci < nc; ci++) {
                long sub = strtol(p, &ep, 10); p = ep;
                w += snprintf(modbuf + w, sizeof(modbuf) - (size_t)w, " %ld", sub);
                for (int si = 0; si < sub; si++) {
                    (void)strtol(p, &ep, 10); p = ep;
                    w += snprintf(modbuf + w, sizeof(modbuf) - (size_t)w, " -1");
                }
            }
            copy[i_ivt] = modbuf;
        }

        VerifyStats st;
        if (verify_tree_lines(v, copy, m, &st)) {
            printf("  [FAIL!] Tamper #%2d (%s) WAS NOT REJECTED!\n", t, desc);
            exit(1);
        } else {
            rejected++;
            printf("  [PASS]  Tamper #%2d REJECTED (%s): %s\n", t, desc, st.err);
        }
    }
    free(copy);
    printf("*** ALL %d / 12 ADVERSARIAL TAMPER TESTS REJECTED! ***\n", rejected);
}

static long long now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (long long)ts.tv_sec * 1000LL + (long long)(ts.tv_nsec / 1000000L);
}

int main(int argc, char **argv) {
    long long t0 = now_ms();
    const char *cert_path = "cert_13b_tree.txt";
    int do_tamper = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--tamper") == 0) do_tamper = 1;
        else cert_path = argv[i];
    }

    printf("========================================================================\n");
    printf("C11 ZERO-FLOAT EXACT INTERVAL VERIFIER — LEBESGUE CONSTANT 13b UB\n");
    printf("========================================================================\n");

    init_constants();
    Iv pal_iv = iv_sub(iv_from_int(2), iv_mul_int(INV_SQRT3_IV, 2));
    printf("[CALIBRATION] Pal (1920) 2-2/sqrt(3) exact        : "); print_iv(pal_iv, 12); printf("\n");
    Iv spr_iv = verify_sprague_exact();
    printf("[CALIBRATION] Sprague (1936) S(0) exact enclosure : "); print_iv(spr_iv, 12); printf("\n");

    Geom geom;
    build_exact_geometry(&geom, 1, 74, 27, 100);
    printf("[GEOMETRY]    sigma = 2*atan(1/74), sin = 148/5477, cos = 5475/5477\n");
    printf("              t_R      in "); print_iv(geom.t_R, 12); printf("\n");
    printf("              x_R      in "); print_iv(geom.x_R, 12); printf("\n");
    printf("              x_L_max  in "); print_iv(geom.x_L_max, 12); printf("\n");
    printf("              R-clear  min|p-L(+th)|^2 in "); print_iv(geom.min_d2_Lpth, 10); printf(" (> 1 PROVED!)\n");
    printf("[AREA PROOF]  area(P(sigma))    in "); print_iv(geom.area_P, 12); printf("\n");
    printf("              area(S(sigma))    in "); print_iv(geom.area_S, 12); printf("\n");
    printf("              area(E_H)         in "); print_iv(geom.area_EH, 12); printf("\n");
    printf("              area(A_H^stair_V) in "); print_iv(geom.area_AH_lo, 12); printf("\n");
    printf("              area(A_H^stair_W) in "); print_iv(geom.area_AH_hi, 12); printf("\n");
    printf("              *** area(Omega*)  in "); print_iv(geom.area_Omega_cert, 12); printf(" ***\n");

    Iv claimed = iv_from_frac(84409176LL, 100000000LL);
    Iv gibbs   = iv_from_frac(8440935944LL, 10000000000LL);
    if (!(geom.area_Omega_cert.hi < claimed.lo && geom.area_Omega_cert.hi < gibbs.lo)) {
        fprintf(stderr, "FATAL: Area claim failed!\n");
        return 1;
    }
    printf("              PROVED: area(Omega*) < 0.84409176 < 0.8440935944 (Gibbs 2018)!\n");

    FILE *fp = fopen(cert_path, "rb");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", cert_path); return 1; }
    fseek(fp, 0, SEEK_END);
    long fsz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)fsz + 2);
    if ((long)fread(buf, 1, (size_t)fsz, fp) != fsz) { fprintf(stderr, "Read error\n"); return 1; }
    buf[fsz] = '\0';
    fclose(fp);

    int cap = 16384, n_lines = 0;
    char **lines = (char **)malloc((size_t)cap * sizeof(char *));
    char *cur = buf;
    while (*cur) {
        while (*cur == '\r' || *cur == '\n') cur++;
        if (!*cur) break;
        char *start = cur;
        while (*cur && *cur != '\r' && *cur != '\n') cur++;
        if (*cur) *cur++ = '\0';
        if (n_lines >= cap) { cap *= 2; lines = (char **)realloc(lines, (size_t)cap * sizeof(char *)); }
        lines[n_lines++] = start;
    }

    static Verifier ver;
    init_verifier(&ver, &geom);

    long long tv0 = now_ms();
    VerifyStats st;
    if (!verify_tree_lines(&ver, lines, n_lines, &st)) {
        fprintf(stderr, "VERIFICATION FAILED: %s\n", st.err);
        return 1;
    }
    long long tv1 = now_ms();

    printf("\n*** 100.00%% C11 ZERO-FLOAT CERTIFIED IN %lld ms (total %lld ms)! ***\n",
           tv1 - tv0, tv1 - t0);
    printf("  Nodes verified : %d (splits=%d, empty=%d, ivt=%d)\n",
           st.nodes, st.splits, st.empty, st.ivt);
    printf("  Empty breakdown: diam=%d, N1=%d, L1=%d, N2=%d, L2=%d, h_infeas=%d\n",
           st.empty_reasons[0], st.empty_reasons[1], st.empty_reasons[2],
           st.empty_reasons[3], st.empty_reasons[4], st.empty_reasons[5]);
    printf("  Worst IVT 4-HP margin : "); print_iv((Iv){st.worst_ivt_margin, st.worst_ivt_margin}, 8); printf(" (< 0 PROVED!)\n");
    printf("  Min IVT sign margin   : "); print_iv((Iv){st.min_sign_margin, st.min_sign_margin}, 8); printf(" (> 0 PROVED!)\n");

    if (do_tamper) {
        run_tamper_suite(&ver, lines, n_lines);
    }

    free(lines);
    free(buf);
    return 0;
}
