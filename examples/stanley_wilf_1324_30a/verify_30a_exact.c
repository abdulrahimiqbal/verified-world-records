/*
 * Standalone C11 Zero-Float Exact Verifier for Constant 30a:
 *   Stanley-Wilf Limit of Av(1324):
 *     10.4561 = 104561/10000 <= C_{30a} <= 112501049/8571860 < 13.12447 < 13.1245
 *
 * ZERO hardware floating-point types (no float/double anywhere) and ZERO external
 * math/bignum libraries (pure C11 stdlib only).
 *
 * - Part I  (UB): Rebuilds the 3,332-state, 19,393-inequality legal-word Delta<=2
 *   shuffle automaton from scratch; checks ALL 19,393 Collatz-Wielandt inequalities
 *   in exact __int128 arithmetic; verifies ALL 39 Krawczyk continuation boxes,
 *   contraction norms < 1, endpoint overlaps, and final product bound < 13.12447
 *   in 192-bit exact outward-rounded integer-mantissa dyadic interval arithmetic.
 * - Part II (LB): Verifies exact Rouche root-selection (< 16), r(0) sign bracket &
 *   monotonicity inside Rouche disc, exact u-power-series dual-in-w enclosures of
 *   mu_1..mu_12, W_bar < W_cap, left/right q-tails, and all 16 tangent-endpoint
 *   weak-LP dual intervals proving global min Phi(z0) > 0 => C_{30a} >= 10.4561.
 * - Part III: 10 built-in adversarial tamper controls (5 UB + 5 LB), all rejected.
 *
 * Compile:
 *   clang -O2 -Wall -Wextra -Werror -std=c11 verify_30a_exact.c -o verify_30a_exact
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __uint128_t u128;
typedef __int128_t  i128;

/* =========================================================================
 * 1. Exact 192-bit Software Dyadic BigFloat (ZERO hardware float/double!)
 *    Value = (zero ? 0 : (neg ? -1 : +1) * M * 2^(exp - 192))
 *    where M = m[0] + m[1]*2^64 + m[2]*2^128 is normalized: m[2] >= 2^63.
 * ========================================================================= */
typedef struct {
    uint64_t m[3];
    int32_t  exp;
    int8_t   sign; /* -1, 0, +1 */
} bf_t;

typedef struct {
    bf_t lo;
    bf_t hi;
} iv_t;

enum { RD_DOWN = 0, RD_UP = 1 };

static inline bf_t bf_zero(void) {
    bf_t r = {{0, 0, 0}, 0, 0};
    return r;
}

static inline bf_t bf_neg(bf_t a) {
    a.sign = (int8_t)(-a.sign);
    return a;
}

static inline int clz64(uint64_t x) {
    return __builtin_clzll(x);
}

static int u192_cmp(const uint64_t a[3], const uint64_t b[3]) {
    if (a[2] != b[2]) return (a[2] > b[2]) ? 1 : -1;
    if (a[1] != b[1]) return (a[1] > b[1]) ? 1 : -1;
    if (a[0] != b[0]) return (a[0] > b[0]) ? 1 : -1;
    return 0;
}

static int bf_cmp(bf_t a, bf_t b) {
    if (a.sign != b.sign) return (a.sign > b.sign) ? 1 : -1;
    if (a.sign == 0) return 0;
    int c;
    if (a.exp != b.exp) c = (a.exp > b.exp) ? 1 : -1;
    else c = u192_cmp(a.m, b.m);
    return (a.sign > 0) ? c : -c;
}

static inline bf_t bf_min(bf_t a, bf_t b) { return bf_cmp(a, b) <= 0 ? a : b; }
static inline bf_t bf_max(bf_t a, bf_t b) { return bf_cmp(a, b) >= 0 ? a : b; }

static void u192_inc(uint64_t m[3], int32_t *exp) {
    if (++m[0] == 0) {
        if (++m[1] == 0) {
            if (++m[2] == 0) {
                m[2] = (uint64_t)1 << 63;
                (*exp)++;
            }
        }
    }
}

/* Round magnitude M (normalized: m[2] >= 2^63) with sticky bit & sign toward rd */
static bf_t bf_round_norm(uint64_t m[3], int32_t exp, int8_t sign, int sticky, int rd) {
    bf_t r;
    r.m[0] = m[0]; r.m[1] = m[1]; r.m[2] = m[2];
    r.exp = exp; r.sign = sign;
    int away = (sign > 0 && rd == RD_UP) || (sign < 0 && rd == RD_DOWN);
    if (sticky && away) {
        u192_inc(r.m, &r.exp);
    }
    return r;
}

static bf_t bf_from_i64(int64_t v) {
    if (v == 0) return bf_zero();
    int8_t s = (v < 0) ? -1 : 1;
    uint64_t u = (v < 0) ? (uint64_t)(-(v + 1)) + 1ULL : (uint64_t)v;
    int lz = clz64(u);
    bf_t r = {{0, 0, u << lz}, 64 - lz, s};
    return r;
}

/* Exact 192-bit addition of two unsigned 192-bit numbers, returning carry */
static uint64_t u192_add(uint64_t out[3], const uint64_t a[3], const uint64_t b[3]) {
    u128 s = (u128)a[0] + b[0];
    out[0] = (uint64_t)s;
    s = (u128)a[1] + b[1] + (s >> 64);
    out[1] = (uint64_t)s;
    s = (u128)a[2] + b[2] + (s >> 64);
    out[2] = (uint64_t)s;
    return (uint64_t)(s >> 64);
}

/* Exact 192-bit subtraction a - b assuming a >= b */
static void u192_sub(uint64_t out[3], const uint64_t a[3], const uint64_t b[3]) {
    uint64_t bor = 0;
    for (int i = 0; i < 3; i++) {
        u128 sub = (u128)b[i] + bor;
        if ((u128)a[i] >= sub) {
            out[i] = (uint64_t)((u128)a[i] - sub);
            bor = 0;
        } else {
            out[i] = (uint64_t)(((u128)1 << 64) + a[i] - sub);
            bor = 1;
        }
    }
}

/* Shift right 192-bit value by k (0 <= k <= 192), returning sticky (any shifted-out bit != 0) */
static int u192_shr(uint64_t out[3], const uint64_t a[3], int k) {
    if (k <= 0) {
        out[0] = a[0]; out[1] = a[1]; out[2] = a[2];
        return 0;
    }
    if (k >= 192) {
        int st = (a[0] | a[1] | a[2]) != 0;
        out[0] = out[1] = out[2] = 0;
        return st;
    }
    int w = k / 64, b = k % 64;
    int sticky = 0;
    for (int i = 0; i < w; i++) if (a[i] != 0) sticky = 1;
    uint64_t tmp[3] = {0, 0, 0};
    for (int i = w; i < 3; i++) tmp[i - w] = a[i];
    if (b > 0) {
        if ((tmp[0] & (((uint64_t)1 << b) - 1)) != 0) sticky = 1;
        out[0] = (tmp[0] >> b) | (tmp[1] << (64 - b));
        out[1] = (tmp[1] >> b) | (tmp[2] << (64 - b));
        out[2] = (tmp[2] >> b);
    } else {
        out[0] = tmp[0]; out[1] = tmp[1]; out[2] = tmp[2];
    }
    return sticky;
}

static void u192_shl(uint64_t out[3], const uint64_t a[3], int k) {
    if (k <= 0) { out[0] = a[0]; out[1] = a[1]; out[2] = a[2]; return; }
    int w = k / 64, b = k % 64;
    uint64_t tmp[3] = {0, 0, 0};
    for (int i = 2; i >= w; i--) tmp[i] = a[i - w];
    if (b > 0) {
        out[2] = (tmp[2] << b) | (tmp[1] >> (64 - b));
        out[1] = (tmp[1] << b) | (tmp[0] >> (64 - b));
        out[0] = (tmp[0] << b);
    } else {
        out[0] = tmp[0]; out[1] = tmp[1]; out[2] = tmp[2];
    }
}

static bf_t bf_add_rd(bf_t a, bf_t b, int rd) {
    if (a.sign == 0) return b;
    if (b.sign == 0) return a;
    /* Order so |a| >= |b| */
    int swap = 0;
    if (a.exp < b.exp) swap = 1;
    else if (a.exp == b.exp && u192_cmp(a.m, b.m) < 0) swap = 1;
    if (swap) { bf_t t = a; a = b; b = t; }

    int32_t diff = a.exp - b.exp;
    if (diff > 194) {
        /* b is strictly smaller than 1/4 ulp of a */
        if (a.sign == b.sign) {
            return bf_round_norm(a.m, a.exp, a.sign, 1, rd);
        } else {
            /* |a| - |b|: if rounding toward zero (away=0), decrement a by 1 ulp */
            int away = (a.sign > 0 && rd == RD_UP) || (a.sign < 0 && rd == RD_DOWN);
            if (away) return a;
            uint64_t m[3] = {a.m[0], a.m[1], a.m[2]};
            int32_t exp = a.exp;
            if (m[0] == 0 && m[1] == 0 && m[2] == ((uint64_t)1 << 63)) {
                m[0] = m[1] = m[2] = ~0ULL;
                exp--;
            } else {
                uint64_t one[3] = {1, 0, 0};
                u192_sub(m, m, one);
            }
            return bf_round_norm(m, exp, a.sign, 0, rd);
        }
    }

    if (a.sign == b.sign) {
        uint64_t bs[3];
        int st = u192_shr(bs, b.m, (int)diff);
        uint64_t sum[3];
        uint64_t cy = u192_add(sum, a.m, bs);
        int32_t exp = a.exp;
        if (cy) {
            if (sum[0] & 1ULL) st = 1;
            sum[0] = (sum[0] >> 1) | (sum[1] << 63);
            sum[1] = (sum[1] >> 1) | (sum[2] << 63);
            sum[2] = (sum[2] >> 1) | ((uint64_t)1 << 63);
            exp++;
        }
        return bf_round_norm(sum, exp, a.sign, st, rd);
    } else {
        /* Subtraction |a| - |b| >= 0. Use 256-bit (4-limb) shift for exactness when diff == 1! */
        if (diff == 0 && u192_cmp(a.m, b.m) == 0) return bf_zero();
        uint64_t bs[3];
        int st = u192_shr(bs, b.m, (int)diff);
        /* Note: actual value is (a.m - bs) - (fractional part of b if st) */
        /* For exactness when a.m - bs normalizes left by 1 bit (only possible if diff <= 1),
           handle diff == 1 with 1 guard bit explicitly! */
        uint64_t d[3];
        int32_t exp = a.exp;
        if (diff == 1) {
            uint64_t guard = b.m[0] & 1ULL;
            /* a_ext = (a.m << 1), b_ext = b.m (exact, zero sticky!) */
            /* Compute 4-limb difference: (a.m << 1) - b.m */
            uint64_t a4[4] = { a.m[0] << 1, (a.m[1] << 1) | (a.m[0] >> 63),
                               (a.m[2] << 1) | (a.m[1] >> 63), a.m[2] >> 63 };
            uint64_t b4[4] = { b.m[0], b.m[1], b.m[2], 0 };
            uint64_t d4[4], bor = 0;
            for (int i = 0; i < 4; i++) {
                u128 sub = (u128)b4[i] + bor;
                if ((u128)a4[i] >= sub) { d4[i] = (uint64_t)((u128)a4[i] - sub); bor = 0; }
                else { d4[i] = (uint64_t)(((u128)1 << 64) + a4[i] - sub); bor = 1; }
            }
            (void)guard;
            if (d4[3]) {
                /* Result >= 2^192: shift right by 1 */
                st = (int)(d4[0] & 1ULL);
                d[0] = (d4[0] >> 1) | (d4[1] << 63);
                d[1] = (d4[1] >> 1) | (d4[2] << 63);
                d[2] = (d4[2] >> 1) | (d4[3] << 63);
                /* Exact value is (d + st/2) * 2^(exp-192) */
                return bf_round_norm(d, exp, a.sign, st, rd);
            } else {
                /* Result < 2^192: exact in d4[0..2] with exp - 1! */
                d[0] = d4[0]; d[1] = d4[1]; d[2] = d4[2];
                exp--;
                int sh = 0;
                if (d[2]) sh = clz64(d[2]);
                else if (d[1]) sh = 64 + clz64(d[1]);
                else sh = 128 + clz64(d[0]);
                u192_shl(d, d, sh);
                exp -= sh;
                return bf_round_norm(d, exp, a.sign, 0, rd);
            }
        }
        /* For diff == 0 or diff >= 2:
           If diff == 0: st == 0, exact!
           If diff >= 2: a.m >= 2^191 and bs <= 2^190 - 1, so a.m - bs >= 2^190 (at most 1 bit shift!) */
        u192_sub(d, a.m, bs);
        if (st) {
            /* True value is strictly LESS than d by eps in (0, 1) ulp!
               So true value lies in (d - 1, d).
               If rounding AWAY from zero, keep d (already upper bound on magnitude!).
               If rounding TOWARD zero, subtract 1 from d! */
            int away = (a.sign > 0 && rd == RD_UP) || (a.sign < 0 && rd == RD_DOWN);
            if (!away) {
                uint64_t one[3] = {1, 0, 0};
                u192_sub(d, d, one);
            }
        }
        if ((d[0] | d[1] | d[2]) == 0) return bf_zero();
        int sh = 0;
        if (d[2]) sh = clz64(d[2]);
        else if (d[1]) sh = 64 + clz64(d[1]);
        else sh = 128 + clz64(d[0]);
        u192_shl(d, d, sh);
        exp -= sh;
        return bf_round_norm(d, exp, a.sign, 0, rd);
    }
}

static inline bf_t bf_sub_rd(bf_t a, bf_t b, int rd) {
    return bf_add_rd(a, bf_neg(b), rd);
}

static bf_t bf_mul_rd(bf_t a, bf_t b, int rd) {
    if (a.sign == 0 || b.sign == 0) return bf_zero();
    int8_t s = (int8_t)(a.sign * b.sign);
    uint64_t p[6] = {0, 0, 0, 0, 0, 0};
    for (int i = 0; i < 3; i++) {
        uint64_t cy = 0;
        for (int j = 0; j < 3; j++) {
            u128 cur = (u128)a.m[i] * b.m[j] + p[i + j] + cy;
            p[i + j] = (uint64_t)cur;
            cy = (uint64_t)(cur >> 64);
        }
        p[i + 3] += cy;
    }
    int32_t exp = a.exp + b.exp;
    uint64_t m[3];
    int st;
    if (p[5] & ((uint64_t)1 << 63)) {
        m[0] = p[3]; m[1] = p[4]; m[2] = p[5];
        st = (p[0] | p[1] | p[2]) != 0;
    } else {
        /* Shift left by 1 (since both inputs >= 2^191, product >= 2^382 => bit 382 is 1!) */
        m[2] = (p[5] << 1) | (p[4] >> 63);
        m[1] = (p[4] << 1) | (p[3] >> 63);
        m[0] = (p[3] << 1) | (p[2] >> 63);
        st = ((p[2] & (((uint64_t)1 << 63) - 1)) | p[1] | p[0]) != 0;
        exp--;
    }
    return bf_round_norm(m, exp, s, st, rd);
}

static bf_t bf_div_rd(bf_t a, bf_t b, int rd) {
    if (b.sign == 0) { fprintf(stderr, "FATAL: division by zero\n"); exit(2); }
    if (a.sign == 0) return bf_zero();
    int8_t s = (int8_t)(a.sign * b.sign);
    int32_t exp = a.exp - b.exp;
    /* Compare a.m vs b.m: if a.m >= b.m, quotient in [1, 2), exp += 1; else quotient in [1/2, 1) */
    uint64_t rem[4] = {a.m[0], a.m[1], a.m[2], 0};
    uint64_t div[4] = {b.m[0], b.m[1], b.m[2], 0};
    int ge = (u192_cmp(a.m, b.m) >= 0);
    if (ge) exp++;
    else {
        /* rem <<= 1 so first quotient bit is guaranteed 1! */
        rem[3] = rem[2] >> 63;
        rem[2] = (rem[2] << 1) | (rem[1] >> 63);
        rem[1] = (rem[1] << 1) | (rem[0] >> 63);
        rem[0] = (rem[0] << 1);
    }
    uint64_t q[3] = {0, 0, 0};
    for (int bit = 191; bit >= 0; bit--) {
        /* Check if rem >= div */
        int cmp = 0;
        for (int i = 3; i >= 0; i--) {
            if (rem[i] != div[i]) { cmp = (rem[i] > div[i]) ? 1 : -1; break; }
        }
        if (cmp >= 0) {
            uint64_t bor = 0;
            for (int i = 0; i < 4; i++) {
                u128 sub = (u128)div[i] + bor;
                if ((u128)rem[i] >= sub) { rem[i] = (uint64_t)((u128)rem[i] - sub); bor = 0; }
                else { rem[i] = (uint64_t)(((u128)1 << 64) + rem[i] - sub); bor = 1; }
            }
            q[bit / 64] |= ((uint64_t)1 << (bit % 64));
        }
        if (bit > 0) {
            rem[3] = (rem[3] << 1) | (rem[2] >> 63);
            rem[2] = (rem[2] << 1) | (rem[1] >> 63);
            rem[1] = (rem[1] << 1) | (rem[0] >> 63);
            rem[0] = (rem[0] << 1);
        }
    }
    int st = (rem[0] | rem[1] | rem[2] | rem[3]) != 0;
    return bf_round_norm(q, exp, s, st, rd);
}

static bf_t bf_sqrt_rd(bf_t a, int rd) {
    if (a.sign <= 0) { fprintf(stderr, "FATAL: sqrt of non-positive\n"); exit(2); }
    /* Represent a = R * 2^(2k - 384) where R in [2^382, 2^384) so sqrt(R) in [2^191, 2^192)! */
    int32_t e = a.exp;
    uint64_t rad[6] = {0, 0, 0, a.m[0], a.m[1], a.m[2]};
    if (e & 1) {
        /* e = 2k + 1 => a = (a.m * 2^191) * 2^(2(k+1) - 384), shift rad right by 1! */
        rad[2] = rad[3] << 63;
        rad[3] = (rad[3] >> 1) | (rad[4] << 63);
        rad[4] = (rad[4] >> 1) | (rad[5] << 63);
        rad[5] = (rad[5] >> 1);
        e++;
    }
    int32_t out_exp = e / 2;
    /* Restoring binary square root of 384-bit rad[0..5] -> 192-bit root[0..2] */
    uint64_t rem[4] = {0, 0, 0, 0};
    uint64_t root[4] = {0, 0, 0, 0};
    for (int step = 191; step >= 0; step--) {
        /* Pull 2 bits from rad at bit positions (2*step + 1, 2*step) */
        int bpos = 2 * step;
        uint64_t two_bits = (rad[bpos / 64] >> (bpos % 64)) & 3ULL;
        rem[3] = (rem[3] << 2) | (rem[2] >> 62);
        rem[2] = (rem[2] << 2) | (rem[1] >> 62);
        rem[1] = (rem[1] << 2) | (rem[0] >> 62);
        rem[0] = (rem[0] << 2) | two_bits;
        /* trial = (root << 2) | 1 */
        uint64_t tri[4];
        tri[3] = (root[3] << 2) | (root[2] >> 62);
        tri[2] = (root[2] << 2) | (root[1] >> 62);
        tri[1] = (root[1] << 2) | (root[0] >> 62);
        tri[0] = (root[0] << 2) | 1ULL;
        /* root <<= 1 */
        root[3] = (root[3] << 1) | (root[2] >> 63);
        root[2] = (root[2] << 1) | (root[1] >> 63);
        root[1] = (root[1] << 1) | (root[0] >> 63);
        root[0] = (root[0] << 1);
        int cmp = 0;
        for (int i = 3; i >= 0; i--) {
            if (rem[i] != tri[i]) { cmp = (rem[i] > tri[i]) ? 1 : -1; break; }
        }
        if (cmp >= 0) {
            uint64_t bor = 0;
            for (int i = 0; i < 4; i++) {
                u128 sub = (u128)tri[i] + bor;
                if ((u128)rem[i] >= sub) { rem[i] = (uint64_t)((u128)rem[i] - sub); bor = 0; }
                else { rem[i] = (uint64_t)(((u128)1 << 64) + rem[i] - sub); bor = 1; }
            }
            root[0] |= 1ULL;
        }
    }
    int st = (rem[0] | rem[1] | rem[2] | rem[3]) != 0;
    uint64_t out[3] = {root[0], root[1], root[2]};
    return bf_round_norm(out, out_exp, 1, st, rd);
}

/* =========================================================================
 * 2. Outward-Rounded Interval Operations (iv_t)
 * ========================================================================= */
static inline iv_t iv_pt(bf_t x) { iv_t r = {x, x}; return r; }
static inline iv_t iv_i64(int64_t v) { bf_t b = bf_from_i64(v); return iv_pt(b); }
static inline iv_t iv_neg(iv_t a) { iv_t r = {bf_neg(a.hi), bf_neg(a.lo)}; return r; }
static inline iv_t iv_add(iv_t a, iv_t b) {
    iv_t r = {bf_add_rd(a.lo, b.lo, RD_DOWN), bf_add_rd(a.hi, b.hi, RD_UP)};
    return r;
}
static inline iv_t iv_sub(iv_t a, iv_t b) {
    iv_t r = {bf_sub_rd(a.lo, b.hi, RD_DOWN), bf_sub_rd(a.hi, b.lo, RD_UP)};
    return r;
}
static iv_t iv_mul(iv_t a, iv_t b) {
    bf_t lo = bf_min(bf_min(bf_mul_rd(a.lo, b.lo, RD_DOWN), bf_mul_rd(a.lo, b.hi, RD_DOWN)),
                     bf_min(bf_mul_rd(a.hi, b.lo, RD_DOWN), bf_mul_rd(a.hi, b.hi, RD_DOWN)));
    bf_t hi = bf_max(bf_max(bf_mul_rd(a.lo, b.lo, RD_UP), bf_mul_rd(a.lo, b.hi, RD_UP)),
                     bf_max(bf_mul_rd(a.hi, b.lo, RD_UP), bf_mul_rd(a.hi, b.hi, RD_UP)));
    iv_t r = {lo, hi};
    return r;
}
static int iv_inv(iv_t a, iv_t *out) {
    if (a.lo.sign <= 0 && a.hi.sign >= 0) return 0; /* spans zero */
    bf_t one = bf_from_i64(1);
    out->lo = bf_div_rd(one, a.hi, RD_DOWN);
    out->hi = bf_div_rd(one, a.lo, RD_UP);
    return 1;
}
static int iv_div(iv_t a, iv_t b, iv_t *out) {
    iv_t ib;
    if (!iv_inv(b, &ib)) return 0;
    *out = iv_mul(a, ib);
    return 1;
}
static int iv_sqrt(iv_t a, iv_t *out) {
    if (a.lo.sign <= 0) return 0;
    out->lo = bf_sqrt_rd(a.lo, RD_DOWN);
    out->hi = bf_sqrt_rd(a.hi, RD_UP);
    return 1;
}
static bf_t iv_abs_max(iv_t a) {
    bf_t al = (a.lo.sign < 0) ? bf_neg(a.lo) : a.lo;
    bf_t ah = (a.hi.sign < 0) ? bf_neg(a.hi) : a.hi;
    return bf_max(al, ah);
}

/* Parse decimal integer string (exact up to 57 digits) into outward-rounded iv_t */
static iv_t iv_parse_uint(const char *s, int len) {
    iv_t acc = iv_i64(0);
    iv_t ten = iv_i64(10);
    for (int i = 0; i < len; i++) {
        if (s[i] < '0' || s[i] > '9') { fprintf(stderr, "Bad digit\n"); exit(2); }
        acc = iv_add(iv_mul(acc, ten), iv_i64(s[i] - '0'));
    }
    return acc;
}

/* Parse exact rational string "[-]?num[/den]" into outward-rounded iv_t */
static iv_t iv_parse_rat(const char *s) {
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    const char *sl = strchr(s, '/');
    iv_t res;
    if (!sl) {
        res = iv_parse_uint(s, (int)strlen(s));
    } else {
        iv_t num = iv_parse_uint(s, (int)(sl - s));
        iv_t den = iv_parse_uint(sl + 1, (int)strlen(sl + 1));
        if (!iv_div(num, den, &res)) { fprintf(stderr, "Zero denom in rat\n"); exit(2); }
    }
    return neg ? iv_neg(res) : res;
}

/* Exact rational comparison a_str == b_str or exact integer parsing for small rationals */
typedef struct { i128 num; i128 den; } rat128_t;

static i128 parse_i128_span(const char *s, int len) {
    int neg = 0, i = 0;
    if (i < len && s[i] == '-') { neg = 1; i++; }
    i128 v = 0;
    for (; i < len; i++) v = v * 10 + (s[i] - '0');
    return neg ? -v : v;
}

static rat128_t parse_rat128(const char *s) {
    const char *sl = strchr(s, '/');
    rat128_t r;
    if (!sl) {
        r.num = parse_i128_span(s, (int)strlen(s));
        r.den = 1;
    } else {
        r.num = parse_i128_span(s, (int)(sl - s));
        r.den = parse_i128_span(sl + 1, (int)strlen(sl + 1));
    }
    return r;
}

static int rat128_eq(rat128_t a, rat128_t b) { return a.num * b.den == b.num * a.den; }
static int rat128_lt(rat128_t a, rat128_t b) { return a.num * b.den < b.num * a.den; }

/* Exact outward-rounded natural log of positive bf_t x via instant binary exponent reduction! */
static iv_t bf_log_iv(bf_t x) {
    if (x.sign <= 0) { fprintf(stderr, "FATAL: log of non-positive\n"); exit(2); }
    /* x = 2^k * r with r in [1/2, 1) -> actually shift by 1 so r in [1/2, 1) has exp=0! */
    int32_t k = x.exp;
    bf_t r = x;
    r.exp = 0; /* now r in [1/2, 1) */
    /* Compute ln(2) = 2 * atanh(1/3) and ln(r) = 2 * atanh((r-1)/(r+1)) */
    /* Helper: 2*atanh(y) for |y| <= 1/3 using N = 64 terms -> remainder <= (1/3)^129 / (129 * 8/9) < 2^-204 */
    iv_t one = iv_i64(1), two = iv_i64(2), three = iv_i64(3);
    iv_t y2_ln2, s_ln2 = iv_i64(0), yp_ln2;
    iv_div(one, three, &yp_ln2);
    y2_ln2 = iv_mul(yp_ln2, yp_ln2);
    for (int m = 0; m < 64; m++) {
        iv_t term;
        iv_div(yp_ln2, iv_i64(2 * m + 1), &term);
        s_ln2 = iv_add(s_ln2, term);
        yp_ln2 = iv_mul(yp_ln2, y2_ln2);
    }
    iv_t rem_den, rem_ln2;
    rem_den = iv_mul(iv_i64(129), iv_sub(one, y2_ln2));
    iv_div(yp_ln2, rem_den, &rem_ln2);
    iv_t ln2 = iv_mul(two, (iv_t){s_ln2.lo, bf_add_rd(s_ln2.hi, rem_ln2.hi, RD_UP)});

    /* y = (r - 1) / (r + 1) in [-1/3, 0) */
    iv_t riv = iv_pt(r);
    iv_t y;
    iv_div(iv_sub(riv, one), iv_add(riv, one), &y);
    iv_t y2 = iv_mul(y, y);
    iv_t sr = iv_i64(0), yp = y;
    for (int m = 0; m < 64; m++) {
        iv_t term;
        iv_div(yp, iv_i64(2 * m + 1), &term);
        sr = iv_add(sr, term);
        yp = iv_mul(yp, y2);
    }
    /* Since y <= 0, yp <= 0, remainder is in [yp / (129*(1-y^2)), 0] */
    iv_t rden = iv_mul(iv_i64(129), iv_sub(one, y2));
    iv_t rrem;
    iv_div(yp, rden, &rrem);
    iv_t lnr = iv_mul(two, (iv_t){bf_add_rd(sr.lo, rrem.lo, RD_DOWN), sr.hi});
    return iv_add(lnr, iv_mul(iv_i64(k), ln2));
}

static int iv_log(iv_t a, iv_t *out) {
    if (a.lo.sign <= 0) return 0;
    iv_t l1 = bf_log_iv(a.lo);
    iv_t l2 = bf_log_iv(a.hi);
    out->lo = l1.lo;
    out->hi = l2.hi;
    return 1;
}

/* Format bf_t as fixed-point decimal string (ZERO hardware floats!) */
static void bf_to_dec(bf_t x, int digits, char *buf, size_t bufsz) {
    if (x.sign == 0) { snprintf(buf, bufsz, "0.0"); return; }
    int neg = (x.sign < 0);
    if (neg) x = bf_neg(x);
    /* Multiply x by 10^digits and take integer floor */
    bf_t scale = bf_from_i64(1);
    bf_t ten = bf_from_i64(10);
    for (int i = 0; i < digits; i++) scale = bf_mul_rd(scale, ten, RD_DOWN);
    bf_t sc = bf_mul_rd(x, scale, RD_DOWN);
    /* Extract integer part as u128: value = (m[2]*2^128 + m[1]*2^64 + m[0]) * 2^(exp - 192) */
    u128 val = 0;
    if (sc.sign > 0 && sc.exp > 0) {
        if (sc.exp <= 64) {
            val = (u128)(sc.m[2] >> (64 - sc.exp));
        } else if (sc.exp <= 128) {
            int k = sc.exp - 64;
            val = ((u128)sc.m[2] << k) | (u128)(sc.m[1] >> (64 - k));
        } else {
            val = (u128)-1;
        }
    }
    u128 p10 = 1;
    for (int i = 0; i < digits; i++) p10 *= 10;
    uint64_t whole = (uint64_t)(val / p10);
    uint64_t frac = (uint64_t)(val % p10);
    snprintf(buf, bufsz, "%s%llu.%0*llu", neg ? "-" : "",
             (unsigned long long)whole, digits, (unsigned long long)frac);
}

/* =========================================================================
 * 3. Minimal JSON file loader & key/array extractor
 * ========================================================================= */
static char *read_entire_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "Cannot open %s\n", path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) exit(2);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) exit(2);
    buf[sz] = '\0';
    fclose(f);
    return buf;
}

static const char *find_key(const char *p, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *q = strstr(p, pat);
    if (!q) return NULL;
    q += strlen(pat);
    while (*q == ' ' || *q == '\t' || *q == '\n' || *q == '\r' || *q == ':') q++;
    return q;
}

static const char *read_str_val(const char *p, char *out, size_t maxsz) {
    while (*p && *p != '"') p++;
    if (*p != '"') return NULL;
    p++;
    size_t i = 0;
    while (*p && *p != '"' && i + 1 < maxsz) out[i++] = *p++;
    out[i] = '\0';
    return (*p == '"') ? p + 1 : NULL;
}

/* =========================================================================
 * 4. PART I: Independent UB Automaton Builder + 19,393 Exact Inequalities
 *            + 39-Box Krawczyk Continuation Verifier
 * ========================================================================= */
typedef struct {
    int nfr;
    int rb[3];
    int ar[3];
    int bp;
    int rp;
} hstate_t;

static int hstate_eq(const hstate_t *a, const hstate_t *b) {
    if (a->nfr != b->nfr || a->bp != b->bp || a->rp != b->rp) return 0;
    for (int i = 0; i < a->nfr; i++)
        if (a->rb[i] != b->rb[i] || a->ar[i] != b->ar[i]) return 0;
    return 1;
}

static int step_h_c(const hstate_t *h, int is_red, int lvl, hstate_t *out, int *wt) {
    out->nfr = 0;
    if (!is_red) {
        if (lvl > 0) {
            out->rb[0] = lvl; out->ar[0] = 0; out->nfr = 1;
            for (int i = 0; i < h->nfr; i++) {
                if (h->rb[i] - 1 > lvl) {
                    out->rb[out->nfr] = h->rb[i] - 1;
                    out->ar[out->nfr] = h->ar[i];
                    out->nfr++;
                }
            }
            out->bp = 1; out->rp = h->rp;
            *wt = (lvl == 1) ? (h->bp ? 1 : 2) : (h->bp ? 3 : 4);
            return 1;
        } else {
            for (int i = 0; i < h->nfr; i++) {
                if (h->rb[i] - 1 > 0) {
                    out->rb[out->nfr] = h->rb[i] - 1;
                    out->ar[out->nfr] = h->ar[i];
                    out->nfr++;
                }
            }
            out->bp = 0; out->rp = h->rp;
            *wt = 0;
            return 1;
        }
    } else {
        if (lvl > 0 && h->nfr > 0 && h->ar[0] < lvl) return 0;
        for (int i = 0; i < h->nfr; i++) {
            if (h->ar[i] + 1 < 2) {
                out->rb[out->nfr] = h->rb[i];
                out->ar[out->nfr] = h->ar[i] + 1;
                out->nfr++;
            }
        }
        out->bp = h->bp;
        out->rp = (lvl > 0) ? 1 : 0;
        *wt = (lvl == 0) ? 0 : ((lvl == 1) ? (h->rp ? 1 : 2) : (h->rp ? 3 : 4));
        return 1;
    }
}

typedef struct {
    int nb, wb, nr, wr;
} edge_t;

typedef struct {
    int ns;
    int nineq;
    int *off;
    edge_t *edges;
} aut_t;

static aut_t build_ub_automaton_c(void) {
    hstate_t H[64];
    int nH = 1;
    memset(&H[0], 0, sizeof(H[0]));
    for (int i = 0; i < nH; i++) {
        for (int is_r = 0; is_r < 2; is_r++) {
            for (int lvl = 0; lvl < 3; lvl++) {
                if (is_r && H[i].rp == 1 && lvl == 1) continue;
                hstate_t nh; int wt;
                if (!step_h_c(&H[i], is_r, lvl, &nh, &wt)) continue;
                int found = 0;
                for (int j = 0; j < nH; j++) if (hstate_eq(&H[j], &nh)) { found = 1; break; }
                if (!found) H[nH++] = nh;
            }
        }
    }
    int uw[27][3], nuw = 0, lw[27][3], nlw = 0;
    int u_idx[3][3][3], l_idx[3][3][3];
    memset(u_idx, -1, sizeof(u_idx));
    memset(l_idx, -1, sizeof(l_idx));
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++)
            for (int c = 0; c < 3; c++) {
                if (!(a == 1 && b != 0) && !(b == 1 && c != 0)) {
                    u_idx[a][b][c] = nuw;
                    uw[nuw][0] = a; uw[nuw][1] = b; uw[nuw][2] = c; nuw++;
                }
                if (!(a != 0 && b == 1) && !(b != 0 && c == 1)) {
                    l_idx[a][b][c] = nlw;
                    lw[nlw][0] = a; lw[nlw][1] = b; lw[nlw][2] = c; nlw++;
                }
            }

    int sm[32][27][27];
    memset(sm, -1, sizeof(sm));
    int st_h[4096], st_u[4096], st_l[4096], ns = 0;
    for (int hi = 0; hi < nH; hi++)
        for (int ui = 0; ui < nuw; ui++)
            for (int li = 0; li < nlw; li++) {
                if (H[hi].rp == 1 && lw[li][0] == 1) continue;
                sm[hi][ui][li] = ns;
                st_h[ns] = hi; st_u[ns] = ui; st_l[ns] = li;
                ns++;
            }

    aut_t A;
    A.ns = ns;
    A.off = (int *)malloc((size_t)(ns + 1) * sizeof(int));
    A.edges = (edge_t *)malloc(25000 * sizeof(edge_t));
    int p = 0;
    for (int sid = 0; sid < ns; sid++) {
        A.off[sid] = p;
        int hi = st_h[sid], ui = st_u[sid], li = st_l[sid];
        hstate_t nh_b, nh_r; int wt_b, wt_r;
        step_h_c(&H[hi], 0, uw[ui][0], &nh_b, &wt_b);
        int hib = -1;
        for (int j = 0; j < nH; j++) if (hstate_eq(&H[j], &nh_b)) { hib = j; break; }
        int ok_r = step_h_c(&H[hi], 1, lw[li][0], &nh_r, &wt_r);
        int hir = -1;
        if (ok_r) for (int j = 0; j < nH; j++) if (hstate_eq(&H[j], &nh_r)) { hir = j; break; }
        for (int un = 0; un < 3; un++) {
            if (uw[ui][2] == 1 && un != 0) continue;
            int u2 = u_idx[uw[ui][1]][uw[ui][2]][un];
            int nb = sm[hib][u2][li];
            for (int ln = 0; ln < 3; ln++) {
                if (lw[li][2] != 0 && ln == 1) continue;
                edge_t e;
                e.nb = nb; e.wb = wt_b;
                if (ok_r) {
                    int l2 = l_idx[lw[li][1]][lw[li][2]][ln];
                    e.nr = sm[hir][ui][l2]; e.wr = wt_r;
                } else {
                    e.nr = -1; e.wr = -1;
                }
                A.edges[p++] = e;
            }
        }
    }
    A.off[ns] = p;
    A.nineq = p;
    return A;
}

typedef struct { iv_t f, a, u, aa, au, uu; } jet2_t;

static jet2_t j_const(iv_t c) {
    iv_t z = iv_i64(0);
    jet2_t r = {c, z, z, z, z, z};
    return r;
}
static jet2_t j_add(jet2_t x, jet2_t y) {
    jet2_t r = {iv_add(x.f,y.f), iv_add(x.a,y.a), iv_add(x.u,y.u),
                iv_add(x.aa,y.aa), iv_add(x.au,y.au), iv_add(x.uu,y.uu)};
    return r;
}
static jet2_t j_sub(jet2_t x, jet2_t y) {
    jet2_t r = {iv_sub(x.f,y.f), iv_sub(x.a,y.a), iv_sub(x.u,y.u),
                iv_sub(x.aa,y.aa), iv_sub(x.au,y.au), iv_sub(x.uu,y.uu)};
    return r;
}
static jet2_t j_sc(jet2_t x, iv_t c) {
    jet2_t r = {iv_mul(x.f,c), iv_mul(x.a,c), iv_mul(x.u,c),
                iv_mul(x.aa,c), iv_mul(x.au,c), iv_mul(x.uu,c)};
    return r;
}
static jet2_t j_mul(jet2_t x, jet2_t y) {
    iv_t two = iv_i64(2);
    jet2_t r;
    r.f  = iv_mul(x.f, y.f);
    r.a  = iv_add(iv_mul(x.a, y.f), iv_mul(x.f, y.a));
    r.u  = iv_add(iv_mul(x.u, y.f), iv_mul(x.f, y.u));
    r.aa = iv_add(iv_add(iv_mul(x.aa, y.f), iv_mul(two, iv_mul(x.a, y.a))), iv_mul(x.f, y.aa));
    r.au = iv_add(iv_add(iv_mul(x.au, y.f), iv_mul(x.a, y.u)),
                  iv_add(iv_mul(x.u, y.a), iv_mul(x.f, y.au)));
    r.uu = iv_add(iv_add(iv_mul(x.uu, y.f), iv_mul(two, iv_mul(x.u, y.u))), iv_mul(x.f, y.uu));
    return r;
}
static int j_inv(jet2_t x, jet2_t *out) {
    iv_t r, r2, r3, two = iv_i64(2);
    if (!iv_inv(x.f, &r)) return 0;
    r2 = iv_mul(r, r); r3 = iv_mul(r2, r);
    out->f  = r;
    out->a  = iv_neg(iv_mul(x.a, r2));
    out->u  = iv_neg(iv_mul(x.u, r2));
    out->aa = iv_sub(iv_mul(two, iv_mul(iv_mul(x.a, x.a), r3)), iv_mul(x.aa, r2));
    out->au = iv_sub(iv_mul(two, iv_mul(iv_mul(x.a, x.u), r3)), iv_mul(x.au, r2));
    out->uu = iv_sub(iv_mul(two, iv_mul(iv_mul(x.u, x.u), r3)), iv_mul(x.uu, r2));
    return 1;
}
static int j_div(jet2_t x, jet2_t y, jet2_t *out) {
    jet2_t iy;
    if (!j_inv(y, &iy)) return 0;
    *out = j_mul(x, iy);
    return 1;
}

static int eval_G_c(iv_t A_iv, iv_t u_iv, iv_t z, iv_t x1, iv_t x2, iv_t y, jet2_t *out) {
    iv_t one = iv_i64(1), two = iv_i64(2), four = iv_i64(4);
    iv_t half; iv_div(one, two, &half);
    iv_t z2 = iv_mul(z, z), dx = iv_sub(x1, x2);
    iv_t a_b = iv_neg(iv_mul(iv_mul(x2, z), iv_add(iv_sub(one, z), iv_mul(y, z))));
    iv_t b_b = iv_sub(iv_add(iv_sub(one, z), iv_mul(x2, z)), iv_mul(iv_mul(y, dx), z2));
    iv_t disc_B = iv_add(iv_mul(b_b, b_b), iv_mul(four, a_b)), sq_B, B, D_B, alpha_B;
    if (!iv_sqrt(disc_B, &sq_B)) return 0;
    if (!iv_div(two, iv_add(b_b, sq_B), &B)) return 0;
    D_B = iv_sub(one, iv_mul(iv_mul(x2, z), B));
    if (D_B.lo.sign <= 0) return 0;
    if (!iv_div(iv_add(x1, iv_mul(x2, iv_sub(B, one))), D_B, &alpha_B)) return 0;

    iv_t qa_u = iv_mul(z2, iv_add(one, iv_mul(dx, z)));
    iv_t qb_u = iv_sub(iv_sub(one, iv_mul(iv_add(one, x2), z)), iv_mul(iv_mul(dx, y), z2));
    iv_t qc_u = iv_mul(x2, y);
    iv_t disc_R = iv_sub(iv_mul(qb_u, qb_u), iv_mul(four, iv_mul(qa_u, qc_u))), sq_R;
    if (!iv_sqrt(disc_R, &sq_R)) return 0;
    iv_t half_sum = iv_mul(iv_add(qb_u, sq_R), half), u_R, c_R;
    if (!iv_div(qc_u, half_sum, &u_R)) return 0;
    if (!iv_div(y, iv_add(y, iv_mul(z, u_R)), &c_R)) return 0;

    jet2_t A = {A_iv, one, iv_i64(0), iv_i64(0), iv_i64(0), iv_i64(0)};
    jet2_t u = {u_iv, iv_i64(0), one, iv_i64(0), iv_i64(0), iv_i64(0)};
    jet2_t denom_R = j_sub(j_const(half_sum), j_sc(u, qa_u)), R;
    if (denom_R.f.lo.sign <= 0 || !j_div(j_const(c_R), denom_R, &R)) return 0;
    jet2_t Dd = j_sub(j_const(one), j_sc(A, iv_mul(x2, z)));
    if (Dd.f.lo.sign <= 0) return 0;
    jet2_t L1 = j_sub(j_sc(Dd, iv_sub(one, z)),
                      j_sc(j_add(j_sc(A, x2), j_const(alpha_B)), iv_mul(y, z2)));
    if (L1.f.lo.sign <= 0) return 0;
    jet2_t yzu = j_add(j_const(y), j_sc(u, z));
    if (yzu.f.lo.sign <= 0) return 0;

    jet2_t q1, q2, q3;
    if (!j_div(u, j_sc(yzu, x2), &q1)) return 0;
    jet2_t br1 = j_sub(j_const(iv_sub(one, iv_mul(two, z))), j_sc(u, z2));
    jet2_t br2_num = j_mul(j_sc(A, iv_mul(y, z2)), j_add(j_sc(A, x2), j_sc(R, dx)));
    if (!j_div(br2_num, Dd, &q2)) return 0;
    jet2_t term1 = j_mul(q1, j_add(j_sub(j_const(one), j_mul(br1, A)), q2));

    iv_t dxx2;
    if (!iv_div(dx, x2, &dxx2)) return 0;
    jet2_t t2_num = j_mul(j_sc(j_mul(u, A), iv_mul(dxx2, z2)),
                          j_add(Dd, j_sc(R, iv_mul(iv_mul(y, z2), dx))));
    if (!j_div(t2_num, L1, &q3)) return 0;

    *out = j_add(j_add(A, term1), q3);
    return 1;
}

typedef struct {
    rat128_t z_lo, z_hi;
    iv_t Ac, uc, rA, rU, C00, C01, C11;
} kbox_t;

typedef struct {
    char x1_s[64], x2_s[64], y_s[64];
    char lam_s[64], z0_s[64], mu_s[64], claimed_s[64];
    int ns, nineq, nboxes;
    int64_t v[4096];
    kbox_t boxes[128];
} ub_cert_t;

static void parse_ub_cert(const char *path, ub_cert_t *c) {
    char *txt = read_entire_file(path);
    const char *p;
    p = find_key(txt, "claimed_bound"); read_str_val(p, c->claimed_s, 64);
    p = find_key(txt, "x1"); read_str_val(p, c->x1_s, 64);
    p = find_key(txt, "x2"); read_str_val(p, c->x2_s, 64);
    p = find_key(txt, "y");  read_str_val(p, c->y_s, 64);
    p = find_key(txt, "num_states"); c->ns = atoi(p);
    p = find_key(txt, "num_valid_inequalities"); c->nineq = atoi(p);
    p = find_key(txt, "lam_hi"); read_str_val(p, c->lam_s, 64);
    p = find_key(txt, "v");
    while (*p && *p != '[') p++;
    p++;
    for (int i = 0; i < c->ns; i++) {
        char *endp;
        c->v[i] = strtoll(p, &endp, 10);
        p = endp;
        while (*p == ',' || *p == ' ' || *p == '\n') p++;
    }
    p = find_key(txt, "z0"); read_str_val(p, c->z0_s, 64);
    p = find_key(txt, "mu_hi"); read_str_val(p, c->mu_s, 64);
    p = find_key(txt, "num_boxes"); c->nboxes = atoi(p);
    p = find_key(txt, "boxes");
    char tmp[64];
    for (int i = 0; i < c->nboxes; i++) {
        const char *obj = strchr(p, '{');
        p = find_key(obj, "z_lo"); read_str_val(p, tmp, 64); c->boxes[i].z_lo = parse_rat128(tmp);
        p = find_key(obj, "z_hi"); read_str_val(p, tmp, 64); c->boxes[i].z_hi = parse_rat128(tmp);
        p = find_key(obj, "Ac");   read_str_val(p, tmp, 64); c->boxes[i].Ac   = iv_parse_rat(tmp);
        p = find_key(obj, "uc");   read_str_val(p, tmp, 64); c->boxes[i].uc   = iv_parse_rat(tmp);
        p = find_key(obj, "rA");   read_str_val(p, tmp, 64); c->boxes[i].rA   = iv_parse_rat(tmp);
        p = find_key(obj, "rU");   read_str_val(p, tmp, 64); c->boxes[i].rU   = iv_parse_rat(tmp);
        p = find_key(obj, "C00");  read_str_val(p, tmp, 64); c->boxes[i].C00  = iv_parse_rat(tmp);
        p = find_key(obj, "C01");  read_str_val(p, tmp, 64); c->boxes[i].C01  = iv_parse_rat(tmp);
        p = find_key(obj, "C11");  read_str_val(p, tmp, 64); c->boxes[i].C11  = iv_parse_rat(tmp);
        p = strchr(obj, '}') + 1;
    }
    free(txt);
}

static iv_t rat128_to_iv(rat128_t r) {
    char buf[96];
    snprintf(buf, sizeof(buf), "%lld/%lld", (long long)r.num, (long long)r.den);
    return iv_parse_rat(buf);
}

static int krawczyk_point_refine_c(const kbox_t *b, iv_t z_pt, iv_t x1, iv_t x2, iv_t y,
                                   iv_t *outA, iv_t *outU) {
    iv_t BA = {iv_sub(b->Ac, b->rA).lo, iv_add(b->Ac, b->rA).hi};
    iv_t BU = {iv_sub(b->uc, b->rU).lo, iv_add(b->uc, b->rU).hi};
    iv_t one = iv_i64(1), half; iv_div(one, iv_i64(2), &half);
    for (int it = 0; it < 3; it++) {
        iv_t mA = iv_pt(bf_mul_rd(bf_add_rd(BA.lo, BA.hi, RD_DOWN), half.lo, RD_DOWN));
        iv_t mU = iv_pt(bf_mul_rd(bf_add_rd(BU.lo, BU.hi, RD_DOWN), half.lo, RD_DOWN));
        jet2_t gm, gB;
        if (!eval_G_c(mA, mU, z_pt, x1, x2, y, &gm)) return 0;
        if (!eval_G_c(BA, BU, z_pt, x1, x2, y, &gB)) return 0;
        iv_t dA = iv_sub(BA, mA), dU = iv_sub(BU, mU);
        iv_t M00 = iv_sub(one, iv_add(iv_mul(b->C00, gB.aa), iv_mul(b->C01, gB.au)));
        iv_t M01 = iv_neg(iv_add(iv_mul(b->C00, gB.au), iv_mul(b->C01, gB.uu)));
        iv_t M10 = iv_neg(iv_add(iv_mul(b->C01, gB.aa), iv_mul(b->C11, gB.au)));
        iv_t M11 = iv_sub(one, iv_add(iv_mul(b->C01, gB.au), iv_mul(b->C11, gB.uu)));
        iv_t KA = iv_add(iv_sub(mA, iv_add(iv_mul(b->C00, gm.a), iv_mul(b->C01, gm.u))),
                         iv_add(iv_mul(M00, dA), iv_mul(M01, dU)));
        iv_t KU = iv_add(iv_sub(mU, iv_add(iv_mul(b->C01, gm.a), iv_mul(b->C11, gm.u))),
                         iv_add(iv_mul(M10, dA), iv_mul(M11, dU)));
        bf_t nloA = bf_max(BA.lo, KA.lo), nhiA = bf_min(BA.hi, KA.hi);
        bf_t nloU = bf_max(BU.lo, KU.lo), nhiU = bf_min(BU.hi, KU.hi);
        if (bf_cmp(nloA, nhiA) > 0 || bf_cmp(nloU, nhiU) > 0) return 0;
        BA.lo = nloA; BA.hi = nhiA; BU.lo = nloU; BU.hi = nhiU;
    }
    *outA = BA; *outU = BU;
    return 1;
}

static int verify_ub_c(const aut_t *A, const ub_cert_t *c, char *err, size_t errsz) {
    if (A->ns != c->ns || A->nineq != c->nineq) {
        snprintf(err, errsz, "automaton size mismatch"); return 0;
    }
    for (int i = 0; i < c->ns; i++) {
        if (c->v[i] <= 0) { snprintf(err, errsz, "non-positive v[%d]", i); return 0; }
    }
    rat128_t x1r = parse_rat128(c->x1_s), x2r = parse_rat128(c->x2_s), yr = parse_rat128(c->y_s);
    rat128_t lamr = parse_rat128(c->lam_s);
    /* Exact integer Collatz-Wielandt check for ALL 19,393 inequalities using __int128!
       w[0]=1, w[1]=x1.den/x1.num, w[2]=(x1.den*y.den)/(x1.num*y.num),
       w[3]=x2.den/x2.num, w[4]=(x2.den*y.den)/(x2.num*y.num).
       Common denominator D = x1.num * x2.num * y.num (fits easily: 843*4*4 = 13488!). */
    i128 D = x1r.num * x2r.num * yr.num;
    i128 wn[5] = {
        D,
        x1r.den * x2r.num * yr.num,
        x1r.den * x2r.num * yr.den,
        x1r.num * x2r.den * yr.num,
        x1r.num * x2r.den * yr.den
    };
    i128 rhs_mult = lamr.num * D;
    for (int sid = 0; sid < A->ns; sid++) {
        i128 rhs = rhs_mult * (i128)c->v[sid];
        for (int k = A->off[sid]; k < A->off[sid + 1]; k++) {
            edge_t e = A->edges[k];
            i128 lhs = wn[e.wb] * (i128)c->v[e.nb];
            if (e.nr >= 0) lhs += wn[e.wr] * (i128)c->v[e.nr];
            if (lhs * lamr.den > rhs) {
                snprintf(err, errsz, "Collatz-Wielandt violated at state %d", sid);
                return 0;
            }
        }
    }

    /* Krawczyk 39-box continuation check */
    iv_t x1 = iv_parse_rat(c->x1_s), x2 = iv_parse_rat(c->x2_s), y = iv_parse_rat(c->y_s);
    iv_t one = iv_i64(1);
    rat128_t z0r = parse_rat128(c->z0_s), mur = parse_rat128(c->mu_s), clm = parse_rat128(c->claimed_s);
    if (z0r.num <= 0 || mur.num * z0r.num < mur.den * z0r.den) {
        snprintf(err, errsz, "invalid z0/mu_hi"); return 0;
    }
    rat128_t zero_r = {0, 1};
    for (int i = 0; i < c->nboxes; i++) {
        const kbox_t *b = &c->boxes[i];
        if (!rat128_lt(b->z_lo, b->z_hi) || b->rA.lo.sign <= 0 || b->rU.lo.sign <= 0) {
            snprintf(err, errsz, "bad box geometry %d", i); return 0;
        }
        iv_t detC = iv_sub(iv_mul(b->C00, b->C11), iv_mul(b->C01, b->C01));
        if (detC.lo.sign <= 0 && detC.hi.sign >= 0) {
            snprintf(err, errsz, "singular C at box %d", i); return 0;
        }
        iv_t BA = {iv_sub(b->Ac, b->rA).lo, iv_add(b->Ac, b->rA).hi};
        iv_t BU = {iv_sub(b->uc, b->rU).lo, iv_add(b->uc, b->rU).hi};
        if (i == 0) {
            if (!rat128_eq(b->z_lo, zero_r)) { snprintf(err, errsz, "box 0 must start at 0"); return 0; }
            iv_t u0 = iv_mul(x2, y);
            if (bf_cmp(BA.lo, one.lo) > 0 || bf_cmp(one.hi, BA.hi) > 0 ||
                bf_cmp(BU.lo, u0.lo) > 0 || bf_cmp(u0.hi, BU.hi) > 0) {
                snprintf(err, errsz, "initial root not in box 0"); return 0;
            }
        } else {
            if (!rat128_eq(b->z_lo, c->boxes[i - 1].z_hi)) {
                snprintf(err, errsz, "gap between box %d and %d", i - 1, i); return 0;
            }
            iv_t pKA, pKU;
            if (!krawczyk_point_refine_c(&c->boxes[i - 1], rat128_to_iv(b->z_lo), x1, x2, y, &pKA, &pKU)) {
                snprintf(err, errsz, "point refine failed at box %d", i); return 0;
            }
            if (bf_cmp(pKA.lo, BA.lo) < 0 || bf_cmp(pKA.hi, BA.hi) > 0 ||
                bf_cmp(pKU.lo, BU.lo) < 0 || bf_cmp(pKU.hi, BU.hi) > 0) {
                snprintf(err, errsz, "endpoint overlap failed at box %d", i); return 0;
            }
        }
        iv_t Iz = {rat128_to_iv(b->z_lo).lo, rat128_to_iv(b->z_hi).hi};
        jet2_t gc, gB;
        if (!eval_G_c(b->Ac, b->uc, Iz, x1, x2, y, &gc) || !eval_G_c(BA, BU, Iz, x1, x2, y, &gB)) {
            snprintf(err, errsz, "eval_G domain error at box %d", i); return 0;
        }
        iv_t stepA = iv_neg(iv_add(iv_mul(b->C00, gc.a), iv_mul(b->C01, gc.u)));
        iv_t stepU = iv_neg(iv_add(iv_mul(b->C01, gc.a), iv_mul(b->C11, gc.u)));
        iv_t M00 = iv_sub(one, iv_add(iv_mul(b->C00, gB.aa), iv_mul(b->C01, gB.au)));
        iv_t M01 = iv_neg(iv_add(iv_mul(b->C00, gB.au), iv_mul(b->C01, gB.uu)));
        iv_t M10 = iv_neg(iv_add(iv_mul(b->C01, gB.aa), iv_mul(b->C11, gB.au)));
        iv_t M11 = iv_sub(one, iv_add(iv_mul(b->C01, gB.au), iv_mul(b->C11, gB.uu)));
        bf_t n0_num = bf_add_rd(bf_mul_rd(iv_abs_max(M00), b->rA.hi, RD_UP),
                                bf_mul_rd(iv_abs_max(M01), b->rU.hi, RD_UP), RD_UP);
        bf_t n1_num = bf_add_rd(bf_mul_rd(iv_abs_max(M10), b->rA.hi, RD_UP),
                                bf_mul_rd(iv_abs_max(M11), b->rU.hi, RD_UP), RD_UP);
        if (bf_cmp(n0_num, b->rA.lo) >= 0 || bf_cmp(n1_num, b->rU.lo) >= 0) {
            snprintf(err, errsz, "contraction norm >= 1 at box %d", i); return 0;
        }
        iv_t dA = {bf_neg(b->rA.hi), b->rA.hi}, dU = {bf_neg(b->rU.hi), b->rU.hi};
        iv_t KA = iv_add(iv_add(b->Ac, stepA), iv_add(iv_mul(M00, dA), iv_mul(M01, dU)));
        iv_t KU = iv_add(iv_add(b->uc, stepU), iv_add(iv_mul(M10, dA), iv_mul(M11, dU)));
        if (bf_cmp(KA.lo, BA.lo) <= 0 || bf_cmp(KA.hi, BA.hi) >= 0 ||
            bf_cmp(KU.lo, BU.lo) <= 0 || bf_cmp(KU.hi, BU.hi) >= 0) {
            snprintf(err, errsz, "Krawczyk interior containment failed at box %d", i); return 0;
        }
    }
    if (!rat128_eq(c->boxes[c->nboxes - 1].z_hi, z0r)) {
        snprintf(err, errsz, "final box does not reach z0"); return 0;
    }
    /* Final product check: lam_hi * mu_hi <= claimed_bound (exact __int128!) */
    if ((lamr.num * mur.num) * clm.den > clm.num * (lamr.den * mur.den)) {
        snprintf(err, errsz, "lam_hi * mu_hi exceeds claimed_bound"); return 0;
    }
    return 1;
}

/* =========================================================================
 * 5. PART II: Exact LB Verifier (Rouche + r(0) + mu_1..mu_12 + 16 intervals)
 * ========================================================================= */
#define MAX_MU 16
#define MAX_JM 40

typedef struct { iv_t c[MAX_MU]; } ps_t;
typedef struct { ps_t v, d; } dps_t;

static ps_t ps_const(iv_t x, int M) {
    ps_t r; r.c[0] = x;
    for (int i = 1; i < M; i++) r.c[i] = iv_i64(0);
    return r;
}
static ps_t ps_add(ps_t a, ps_t b, int M) {
    ps_t r; for (int i = 0; i < M; i++) r.c[i] = iv_add(a.c[i], b.c[i]); return r;
}
static ps_t ps_sub(ps_t a, ps_t b, int M) {
    ps_t r; for (int i = 0; i < M; i++) r.c[i] = iv_sub(a.c[i], b.c[i]); return r;
}
static ps_t ps_sc(ps_t a, iv_t k, int M) {
    ps_t r; for (int i = 0; i < M; i++) r.c[i] = iv_mul(a.c[i], k); return r;
}
static ps_t ps_mul(ps_t a, ps_t b, int M) {
    ps_t r;
    for (int i = 0; i < M; i++) {
        iv_t s = iv_i64(0);
        for (int j = 0; j <= i; j++) s = iv_add(s, iv_mul(a.c[j], b.c[i - j]));
        r.c[i] = s;
    }
    return r;
}
static int ps_inv(ps_t a, int M, ps_t *out) {
    iv_t inv0;
    if (!iv_inv(a.c[0], &inv0)) return 0;
    out->c[0] = inv0;
    for (int i = 1; i < M; i++) {
        iv_t s = iv_i64(0);
        for (int j = 1; j <= i; j++) s = iv_add(s, iv_mul(a.c[j], out->c[i - j]));
        out->c[i] = iv_neg(iv_mul(s, inv0));
    }
    return 1;
}
static int ps_div(ps_t a, ps_t b, int M, ps_t *out) {
    ps_t ib;
    if (!ps_inv(b, M, &ib)) return 0;
    *out = ps_mul(a, ib, M);
    return 1;
}
static int ps_sqrt(ps_t a, int M, ps_t *out) {
    iv_t s0;
    if (!iv_sqrt(a.c[0], &s0)) return 0;
    iv_t two_s0 = iv_mul(iv_i64(2), s0);
    out->c[0] = s0;
    for (int i = 1; i < M; i++) {
        iv_t s = iv_i64(0);
        for (int j = 1; j < i; j++) s = iv_add(s, iv_mul(out->c[j], out->c[i - j]));
        if (!iv_div(iv_sub(a.c[i], s), two_s0, &out->c[i])) return 0;
    }
    return 1;
}

static dps_t dps_const(ps_t a, int M) {
    dps_t r; r.v = a; r.d = ps_const(iv_i64(0), M); return r;
}
static dps_t dps_add(dps_t a, dps_t b, int M) {
    dps_t r = {ps_add(a.v, b.v, M), ps_add(a.d, b.d, M)}; return r;
}
static dps_t dps_sub(dps_t a, dps_t b, int M) {
    dps_t r = {ps_sub(a.v, b.v, M), ps_sub(a.d, b.d, M)}; return r;
}
static dps_t dps_sc(dps_t a, iv_t k, int M) {
    dps_t r = {ps_sc(a.v, k, M), ps_sc(a.d, k, M)}; return r;
}
static dps_t dps_mul(dps_t a, dps_t b, int M) {
    dps_t r = {ps_mul(a.v, b.v, M), ps_add(ps_mul(a.v, b.d, M), ps_mul(a.d, b.v, M), M)};
    return r;
}
static int dps_inv(dps_t a, int M, dps_t *out) {
    ps_t inv0;
    if (!ps_inv(a.v, M, &inv0)) return 0;
    out->v = inv0;
    out->d = ps_sc(ps_mul(a.d, ps_mul(inv0, inv0, M), M), iv_i64(-1), M);
    return 1;
}
static int dps_div(dps_t a, dps_t b, int M, dps_t *out) {
    dps_t ib;
    if (!dps_inv(b, M, &ib)) return 0;
    *out = dps_mul(a, ib, M);
    return 1;
}

static int eval_H_and_qdH_c(iv_t z_iv, iv_t q_iv, int J_max, iv_t H[], iv_t qdH[]) {
    int M = J_max + 1;
    iv_t rad[MAX_JM], sq[MAX_JM], D[MAX_JM], qD[MAX_JM], invD[MAX_JM], invD2[MAX_JM], qd_invD[MAX_JM];
    iv_t one = iv_i64(1), two = iv_i64(2), four = iv_i64(4);
    iv_t m4z = iv_neg(iv_mul(four, z_iv));
    rad[0] = iv_add(one, m4z);
    for (int i = 1; i < M; i++) rad[i] = m4z;
    if (!iv_sqrt(rad[0], &sq[0])) return 0;
    iv_t two_s0 = iv_mul(two, sq[0]);
    for (int i = 1; i < M; i++) {
        iv_t s = iv_i64(0);
        for (int j = 1; j < i; j++) s = iv_add(s, iv_mul(sq[j], sq[i - j]));
        if (!iv_div(iv_sub(rad[i], s), two_s0, &sq[i])) return 0;
    }
    D[0] = iv_add(iv_sub(two, q_iv), iv_mul(q_iv, sq[0]));
    qD[0] = iv_mul(q_iv, iv_sub(sq[0], one));
    for (int i = 1; i < M; i++) {
        D[i] = iv_mul(q_iv, sq[i]);
        qD[i] = D[i];
    }
    if (!iv_inv(D[0], &invD[0])) return 0;
    for (int i = 1; i < M; i++) {
        iv_t s = iv_i64(0);
        for (int j = 1; j <= i; j++) s = iv_add(s, iv_mul(D[j], invD[i - j]));
        invD[i] = iv_neg(iv_mul(s, invD[0]));
    }
    for (int i = 0; i < M; i++) {
        iv_t s = iv_i64(0);
        for (int j = 0; j <= i; j++) s = iv_add(s, iv_mul(invD[j], invD[i - j]));
        invD2[i] = s;
    }
    for (int i = 0; i < M; i++) {
        iv_t s = iv_i64(0);
        for (int j = 0; j <= i; j++) s = iv_add(s, iv_mul(qD[j], invD2[i - j]));
        qd_invD[i] = iv_neg(s);
    }
    iv_t a1 = iv_i64(0), a2 = iv_i64(0);
    for (int i = 0; i < M; i++) {
        a1 = iv_add(a1, iv_mul(two, invD[i]));
        a2 = iv_add(a2, iv_mul(two, qd_invD[i]));
        H[i] = a1; qdH[i] = a2;
    }
    return 1;
}

typedef struct {
    rat128_t qa, qb, qc;
    iv_t dl[4], dr[4];
} lb_iv_t;

typedef struct {
    char claimed_s[64], z0_s[64], kap_s[64], al_s[64], ah_s[64], bl_s[64];
    char qmin_s[64], qmax_s[64], rlo_s[80], rhi_s[80], Wcap_s[64];
    int K, K_split, J_max, n_ivs;
    iv_t w[MAX_JM];
    lb_iv_t ivs[64];
} lb_cert_t;

static void parse_lb_cert(const char *path, lb_cert_t *c) {
    char *txt = read_entire_file(path);
    const char *p;
    p = find_key(txt, "claimed_bound"); read_str_val(p, c->claimed_s, 64);
    p = find_key(txt, "z0"); read_str_val(p, c->z0_s, 64);
    p = find_key(txt, "kappa"); read_str_val(p, c->kap_s, 64);
    p = find_key(txt, "alpha_lo"); read_str_val(p, c->al_s, 64);
    p = find_key(txt, "alpha_hi"); read_str_val(p, c->ah_s, 64);
    p = find_key(txt, "beta_lo"); read_str_val(p, c->bl_s, 64);
    p = find_key(txt, "K"); c->K = atoi(p);
    p = find_key(txt, "K_split"); c->K_split = atoi(p);
    p = find_key(txt, "J_max"); c->J_max = atoi(p);
    p = find_key(txt, "q_min"); read_str_val(p, c->qmin_s, 64);
    p = find_key(txt, "q_max"); read_str_val(p, c->qmax_s, 64);
    p = find_key(txt, "r0_bracket");
    p = read_str_val(p, c->rlo_s, 80);
    p = read_str_val(p, c->rhi_s, 80);
    for (int j = 0; j < MAX_JM; j++) c->w[j] = iv_i64(0);
    const char *wp = find_key(txt, "w_weights");
    for (int j = 2; j < c->K; j++) {
        char key[16], val[64];
        snprintf(key, sizeof(key), "%d", j);
        const char *q = find_key(wp, key);
        read_str_val(q, val, 64);
        c->w[j] = iv_parse_rat(val);
    }
    p = find_key(txt, "W_cap"); read_str_val(p, c->Wcap_s, 64);
    p = find_key(txt, "intervals");
    c->n_ivs = 0;
    const char *cur = strchr(p, '{');
    char tmp[64];
    while (cur && c->n_ivs < 64) {
        lb_iv_t *iv = &c->ivs[c->n_ivs];
        const char *q;
        q = find_key(cur, "qa"); read_str_val(q, tmp, 64); iv->qa = parse_rat128(tmp);
        q = find_key(cur, "qb"); read_str_val(q, tmp, 64); iv->qb = parse_rat128(tmp);
        q = find_key(cur, "qc"); read_str_val(q, tmp, 64); iv->qc = parse_rat128(tmp);
        q = find_key(cur, "dual_left");
        for (int k = 0; k < 4; k++) { q = read_str_val(q, tmp, 64); iv->dl[k] = iv_parse_rat(tmp); }
        q = find_key(cur, "dual_right");
        for (int k = 0; k < 4; k++) { q = read_str_val(q, tmp, 64); iv->dr[k] = iv_parse_rat(tmp); }
        c->n_ivs++;
        const char *end = strchr(cur, '}');
        cur = strchr(end + 1, '{');
    }
    free(txt);
}

static int eval_A_unmarked_c(iv_t v_iv, iv_t z_c, iv_t D_c, iv_t *out) {
    iv_t one = iv_i64(1), two = iv_i64(2), three = iv_i64(3), four = iv_i64(4);
    iv_t ivv, K_v, c_rhs, P2, P1, P0, disc, sq, den;
    if (!iv_inv(v_iv, &ivv)) return 0;
    K_v = iv_sub(one, iv_mul(z_c, iv_add(iv_add(three, v_iv), ivv)));
    c_rhs = iv_sub(one, iv_mul(iv_mul(z_c, D_c), iv_mul(iv_add(one, v_iv), ivv)));
    P2 = iv_mul(z_c, iv_add(K_v, z_c));
    P1 = iv_sub(iv_neg(K_v), iv_mul(z_c, c_rhs));
    P0 = c_rhs;
    disc = iv_sub(iv_mul(P1, P1), iv_mul(four, iv_mul(P2, P0)));
    if (!iv_sqrt(disc, &sq)) return 0;
    den = iv_add(P1, sq);
    return iv_div(iv_neg(iv_mul(two, P0)), den, out);
}

static int eval_h_and_dh_u0_c(iv_t r_iv, iv_t z_c, iv_t D_c, iv_t v1_0, iv_t v1p_0,
                              iv_t *h_out, iv_t *dh_out) {
    /* Dual-number evaluation of KA(r) - R(0, r) */
    iv_t one = iv_i64(1), two = iv_i64(2), three = iv_i64(3), four = iv_i64(4), zero = iv_i64(0);
    iv_t zc2 = iv_mul(z_c, z_c), zcDc = iv_mul(z_c, D_c);
    /* Represent dual (v, d) as pair */
    #define DADD(a0,a1,b0,b1,o0,o1) do{ o0=iv_add(a0,b0); o1=iv_add(a1,b1); }while(0)
    #define DSUB(a0,a1,b0,b1,o0,o1) do{ o0=iv_sub(a0,b0); o1=iv_sub(a1,b1); }while(0)
    #define DMUL(a0,a1,b0,b1,o0,o1) do{ o0=iv_mul(a0,b0); o1=iv_add(iv_mul(a0,b1),iv_mul(a1,b0)); }while(0)
    iv_t r0 = r_iv, r1 = one;
    iv_t ir0, ir1;
    if (!iv_inv(r0, &ir0)) return 0;
    ir1 = iv_neg(iv_mul(r1, iv_mul(ir0, ir0)));

    iv_t t0, t1, K0, K1, c0, c1, P20, P21, P10, P11, P00, P01;
    DADD(three, zero, r0, r1, t0, t1);
    DADD(t0, t1, ir0, ir1, t0, t1);
    DMUL(z_c, zero, t0, t1, t0, t1);
    DSUB(one, zero, t0, t1, K0, K1);

    iv_t op0, op1; DADD(one, zero, r0, r1, op0, op1);
    DMUL(op0, op1, ir0, ir1, t0, t1);
    DMUL(zcDc, zero, t0, t1, t0, t1);
    DSUB(one, zero, t0, t1, c0, c1);

    DADD(K0, K1, z_c, zero, t0, t1);
    DMUL(z_c, zero, t0, t1, P20, P21);
    DMUL(z_c, zero, c0, c1, t0, t1);
    DSUB(iv_neg(K0), iv_neg(K1), t0, t1, P10, P11);
    P00 = c0; P01 = c1;

    iv_t p1s0, p1s1, p20, p21, d0, d1, sq0, sq1;
    DMUL(P10, P11, P10, P11, p1s0, p1s1);
    DMUL(P20, P21, P00, P01, p20, p21);
    DMUL(four, zero, p20, p21, p20, p21);
    DSUB(p1s0, p1s1, p20, p21, d0, d1);
    if (!iv_sqrt(d0, &sq0)) return 0;
    if (!iv_div(d1, iv_mul(two, sq0), &sq1)) return 0;

    iv_t dn0, dn1, idn0, idn1, Ar0, Ar1;
    DADD(P10, P11, sq0, sq1, dn0, dn1);
    if (!iv_inv(dn0, &idn0)) return 0;
    idn1 = iv_neg(iv_mul(dn1, iv_mul(idn0, idn0)));
    DMUL(iv_neg(iv_mul(two, P00)), iv_neg(iv_mul(two, P01)), idn0, idn1, Ar0, Ar1);

    /* Fr = 1 / (z_c * (1 + v1_0) * (v1p_0 - r)) */
    iv_t fm0, fm1, Fr0, Fr1;
    DSUB(v1p_0, zero, r0, r1, t0, t1);
    DMUL(iv_mul(z_c, iv_add(one, v1_0)), zero, t0, t1, fm0, fm1);
    if (!iv_inv(fm0, &Fr0)) return 0;
    Fr1 = iv_neg(iv_mul(fm1, iv_mul(Fr0, Fr0)));

    /* Rr = z_c^2 * (Ar + Fr - z_c * Ar * Fr) / ((1 - z_c*Ar)*(1 - z_c*Fr)) */
    iv_t af0, af1, s0, s1, num0, num1, da0, da1, df0, df1, rd0, rd1, ird0, ird1, R0, R1;
    DMUL(Ar0, Ar1, Fr0, Fr1, af0, af1);
    DADD(Ar0, Ar1, Fr0, Fr1, s0, s1);
    DMUL(z_c, zero, af0, af1, t0, t1);
    DSUB(s0, s1, t0, t1, t0, t1);
    DMUL(zc2, zero, t0, t1, num0, num1);

    DSUB(one, zero, iv_mul(z_c, Ar0), iv_mul(z_c, Ar1), da0, da1);
    DSUB(one, zero, iv_mul(z_c, Fr0), iv_mul(z_c, Fr1), df0, df1);
    DMUL(da0, da1, df0, df1, rd0, rd1);
    if (!iv_inv(rd0, &ird0)) return 0;
    ird1 = iv_neg(iv_mul(rd1, iv_mul(ird0, ird0)));
    DMUL(num0, num1, ird0, ird1, R0, R1);

    DSUB(K0, K1, R0, R1, *h_out, *dh_out);
    #undef DADD
    #undef DSUB
    #undef DMUL
    return 1;
}

static int verify_lb_c(const lb_cert_t *c, bf_t *min_phi_out, char *err, size_t errsz) {
    rat128_t z0r = parse_rat128(c->z0_s), clm = parse_rat128(c->claimed_s);
    rat128_t alr = parse_rat128(c->al_s), ahr = parse_rat128(c->ah_s), blr = parse_rat128(c->bl_s);
    rat128_t r59 = {5, 9}, r527 = {5, 27}, r14 = {1, 4}, r0 = {0, 1}, r1 = {1, 1};
    if (!rat128_lt(r0, z0r) || !rat128_lt(z0r, r14) || clm.num * z0r.num > clm.den * z0r.den) {
        snprintf(err, errsz, "invalid z0 or claimed_bound"); return 0;
    }
    if (!rat128_lt(r0, alr) || !rat128_lt(alr, r59) || !rat128_lt(r59, ahr) || !rat128_lt(ahr, r1) ||
        !rat128_lt(r0, blr) || !rat128_lt(blr, r527)) {
        snprintf(err, errsz, "invalid alpha/beta bounds"); return 0;
    }
    if (c->K < 3 || c->K_split < c->K || c->J_max != 2 * c->K_split ||
        ahr.num * blr.den >= blr.num * ahr.den * c->K_split) {
        snprintf(err, errsz, "invalid K/K_split/J_max or tail-borrowing budget"); return 0;
    }

    iv_t z_c = iv_parse_rat("4/27"), D_c = iv_parse_rat("27/16");
    iv_t one = iv_i64(1), two = iv_i64(2), three = iv_i64(3), four = iv_i64(4), sixteen = iv_i64(16);

    /* 1. Exact Rouche bound at z = 4/27, u = 1, v_max = 364/729 */
    iv_t v_max = iv_parse_rat("364/729"), CA, CF, CR, b_f1, sq_f1, v1_u1, v1p_u1, tmp;
    if (!eval_A_unmarked_c(v_max, z_c, D_c, &CA)) { snprintf(err, errsz, "CA fail"); return 0; }
    b_f1 = iv_sub(iv_mul(three, z_c), one);
    if (!iv_sqrt(iv_sub(iv_mul(b_f1, b_f1), iv_mul(four, iv_mul(z_c, z_c))), &sq_f1)) return 0;
    iv_div(iv_sub(iv_neg(b_f1), sq_f1), iv_mul(two, z_c), &v1_u1);
    iv_div(iv_add(iv_neg(b_f1), sq_f1), iv_mul(two, z_c), &v1p_u1);
    if (!iv_inv(iv_mul(z_c, iv_mul(iv_add(one, v1_u1), iv_sub(v1p_u1, v_max))), &CF)) return 0;
    iv_t omCA = iv_sub(one, iv_mul(z_c, CA)), omCF = iv_sub(one, iv_mul(z_c, CF));
    if (omCA.lo.sign <= 0 || omCF.lo.sign <= 0) { snprintf(err, errsz, "Rouche denom <= 0"); return 0; }
    iv_div(iv_sub(iv_add(CA, CF), iv_mul(z_c, iv_mul(CA, CF))), iv_mul(omCA, omCF), &CR);
    iv_t rouche = iv_mul(iv_add(one, iv_mul(sixteen, z_c)),
                         iv_add(iv_add(three, v_max), iv_mul(CR, z_c)));
    if (bf_cmp(rouche.hi, sixteen.lo) >= 0) { snprintf(err, errsz, "Rouche >= 16"); return 0; }

    /* 2. Isolate r(0) and compute exact u-power-series for mu_1..mu_{K-1} */
    iv_t rlo_iv = iv_parse_rat(c->rlo_s), rhi_iv = iv_parse_rat(c->rhi_s);
    iv_t disc_lo = iv_sub(z_c, iv_mul(sixteen, iv_mul(z_c, z_c)));
    iv_t disc_hi = iv_add(z_c, iv_mul(sixteen, iv_mul(z_c, z_c)));
    if (bf_cmp(rlo_iv.hi, rhi_iv.lo) >= 0 || bf_cmp(rlo_iv.lo, disc_lo.hi) <= 0 ||
        bf_cmp(rhi_iv.hi, disc_hi.lo) >= 0) {
        snprintf(err, errsz, "r0_bracket invalid or outside Rouche disc"); return 0;
    }

    int M_u = c->K - 1;
    ps_t u_ps = ps_const(iv_i64(0), M_u); u_ps.c[1] = one;
    ps_t b_f = ps_sub(ps_const(iv_sub(iv_mul(two, z_c), one), M_u), ps_sc(u_ps, iv_neg(z_c), M_u), M_u);
    ps_t sq_f;
    if (!ps_sqrt(ps_sub(ps_mul(b_f, b_f, M_u), ps_const(iv_mul(four, iv_mul(z_c, z_c)), M_u), M_u), M_u, &sq_f))
        return 0;
    iv_t inv2zc; iv_div(one, iv_mul(two, z_c), &inv2zc);
    ps_t mb_f = ps_sc(b_f, iv_i64(-1), M_u);
    ps_t v1  = ps_sc(ps_sub(mb_f, sq_f, M_u), inv2zc, M_u);
    ps_t v1p = ps_sc(ps_add(mb_f, sq_f, M_u), inv2zc, M_u);

    iv_t hlo, dlo, hhi, dhi, h0, dh0;
    if (!eval_h_and_dh_u0_c(rlo_iv, z_c, D_c, v1.c[0], v1p.c[0], &hlo, &dlo) ||
        !eval_h_and_dh_u0_c(rhi_iv, z_c, D_c, v1.c[0], v1p.c[0], &hhi, &dhi)) {
        snprintf(err, errsz, "eval h(r0) failed"); return 0;
    }
    if (hlo.hi.sign >= 0 || hhi.lo.sign <= 0) {
        snprintf(err, errsz, "r0_bracket fails sign change"); return 0;
    }
    iv_t r0_iv = {rlo_iv.lo, rhi_iv.hi};
    if (!eval_h_and_dh_u0_c(r0_iv, z_c, D_c, v1.c[0], v1p.c[0], &h0, &dh0) || dh0.lo.sign <= 0) {
        snprintf(err, errsz, "dh/dr <= 0 on r0_bracket"); return 0;
    }

    /* Helper closures via inline loops for A_ps, F_ps, KA_ps, R_ps, g_ps */
    iv_t zc2 = iv_mul(z_c, z_c), zcDc = iv_mul(z_c, D_c);
    ps_t one_ps = ps_const(one, M_u), three_ps = ps_const(three, M_u);
    ps_t one_p_v1 = ps_add(one_ps, v1, M_u);

    ps_t r_ps = ps_const(r0_iv, M_u);
    for (int ki = 1; ki <= M_u; ki++) {
        /* Evaluate res = KA(r_ps) - R(r_ps, A(r_ps)) */
        ps_t inv_r, Kr, cr, P2, P1, disc, sqd, denA, Ar, Fr, numR, denR, Rr, res;
        if (!ps_inv(r_ps, M_u, &inv_r)) return 0;
        Kr = ps_sub(one_ps, ps_sc(ps_add(ps_add(three_ps, r_ps, M_u), inv_r, M_u), z_c, M_u), M_u);
        cr = ps_sub(one_ps, ps_sc(ps_mul(ps_add(one_ps, r_ps, M_u), inv_r, M_u), zcDc, M_u), M_u);
        P2 = ps_sc(ps_add(Kr, ps_const(z_c, M_u), M_u), z_c, M_u);
        P1 = ps_sub(ps_sc(Kr, iv_i64(-1), M_u), ps_sc(cr, z_c, M_u), M_u);
        disc = ps_sub(ps_mul(P1, P1, M_u), ps_sc(ps_mul(P2, cr, M_u), four, M_u), M_u);
        if (!ps_sqrt(disc, M_u, &sqd)) return 0;
        denA = ps_add(P1, sqd, M_u);
        if (!ps_div(ps_sc(cr, iv_i64(-2), M_u), denA, M_u, &Ar)) return 0;
        if (!ps_inv(ps_sc(ps_mul(one_p_v1, ps_sub(v1p, r_ps, M_u), M_u), z_c, M_u), M_u, &Fr)) return 0;
        numR = ps_sc(ps_sub(ps_add(Ar, Fr, M_u), ps_sc(ps_mul(Ar, Fr, M_u), z_c, M_u), M_u), zc2, M_u);
        denR = ps_mul(ps_sub(one_ps, ps_sc(Ar, z_c, M_u), M_u), ps_sub(one_ps, ps_sc(Fr, z_c, M_u), M_u), M_u);
        if (!ps_div(numR, denR, M_u, &Rr)) return 0;
        res = ps_sub(Kr, Rr, M_u);
        if (ki < M_u) {
            if (!iv_div(iv_neg(res.c[ki]), dh0, &r_ps.c[ki])) return 0;
        } else {
            for (int m = 0; m < M_u; m++) {
                if (res.c[m].lo.sign > 0 || res.c[m].hi.sign < 0) {
                    snprintf(err, errsz, "r(u) residual failed at k=%d", m); return 0;
                }
            }
        }
    }

    /* S0, T0 */
    ps_t inv_v1, Kv1, crv1, P2v1, P1v1, dv1, sqv1, Av1, gAv1, S0, Fr_fin, gFr, T0;
    if (!ps_inv(v1, M_u, &inv_v1)) return 0;
    Kv1 = ps_sub(one_ps, ps_sc(ps_add(ps_add(three_ps, v1, M_u), inv_v1, M_u), z_c, M_u), M_u);
    crv1 = ps_sub(one_ps, ps_sc(ps_mul(one_p_v1, inv_v1, M_u), zcDc, M_u), M_u);
    P2v1 = ps_sc(ps_add(Kv1, ps_const(z_c, M_u), M_u), z_c, M_u);
    P1v1 = ps_sub(ps_sc(Kv1, iv_i64(-1), M_u), ps_sc(crv1, z_c, M_u), M_u);
    dv1 = ps_sub(ps_mul(P1v1, P1v1, M_u), ps_sc(ps_mul(P2v1, crv1, M_u), four, M_u), M_u);
    if (!ps_sqrt(dv1, M_u, &sqv1)) return 0;
    if (!ps_div(ps_sc(crv1, iv_i64(-2), M_u), ps_add(P1v1, sqv1, M_u), M_u, &Av1)) return 0;
    if (!ps_div(ps_sc(ps_mul(Av1, Av1, M_u), zc2, M_u), ps_sub(one_ps, ps_sc(Av1, z_c, M_u), M_u), M_u, &gAv1)) return 0;
    if (!ps_div(ps_mul(v1, gAv1, M_u), ps_sc(one_p_v1, z_c, M_u), M_u, &S0)) return 0;
    if (!ps_inv(ps_sc(ps_mul(one_p_v1, ps_sub(v1p, r_ps, M_u), M_u), z_c, M_u), M_u, &Fr_fin)) return 0;
    if (!ps_div(ps_sc(ps_mul(Fr_fin, Fr_fin, M_u), zc2, M_u), ps_sub(one_ps, ps_sc(Fr_fin, z_c, M_u), M_u), M_u, &gFr)) return 0;
    if (!ps_div(ps_mul(r_ps, gFr, M_u), ps_sc(ps_add(one_ps, r_ps, M_u), z_c, M_u), M_u, &T0)) return 0;

    /* Dual-in-w evaluation of P0(w, u) at w = 1/2 */
    iv_t half; iv_div(one, two, &half);
    dps_t wd = {ps_const(half, M_u), ps_const(one, M_u)};
    dps_t oned = dps_const(one_ps, M_u);
    dps_t opw = dps_add(oned, wd, M_u);
    dps_t Awd = dps_mul(opw, opw, M_u);
    dps_t Fwd, invw;
    if (!dps_inv(dps_sc(dps_mul(dps_const(one_p_v1, M_u), dps_sub(dps_const(v1p, M_u), wd, M_u), M_u), z_c, M_u), M_u, &Fwd)) return 0;
    if (!dps_inv(wd, M_u, &invw)) return 0;
    dps_t K0wd = dps_sub(oned, dps_sc(dps_add(dps_const(ps_const(two, M_u), M_u), dps_add(wd, invw, M_u), M_u), z_c, M_u), M_u);
    dps_t KAwd = dps_sub(K0wd, dps_const(ps_const(z_c, M_u), M_u), M_u);
    dps_t omAw = dps_sub(oned, dps_sc(Awd, z_c, M_u), M_u);
    dps_t omFw = dps_sub(oned, dps_sc(Fwd, z_c, M_u), M_u);
    dps_t gAwd, gFwd, Swd, Rwd, Twd, Vwd, P0d;
    if (!dps_div(dps_sc(dps_mul(Awd, Awd, M_u), zc2, M_u), omAw, M_u, &gAwd)) return 0;
    if (!dps_div(dps_sc(dps_mul(Fwd, Fwd, M_u), zc2, M_u), omFw, M_u, &gFwd)) return 0;
    if (!dps_div(dps_sub(gAwd, dps_sc(dps_mul(opw, dps_mul(dps_const(S0, M_u), invw, M_u), M_u), z_c, M_u), M_u),
                 dps_sub(K0wd, dps_const(ps_sc(u_ps, z_c, M_u), M_u), M_u), M_u, &Swd)) return 0;
    if (!dps_div(dps_sc(dps_sub(dps_add(Awd, Fwd, M_u), dps_sc(dps_mul(Awd, Fwd, M_u), z_c, M_u), M_u), zc2, M_u),
                 dps_mul(omAw, omFw, M_u), M_u, &Rwd)) return 0;
    if (!dps_div(dps_sub(gFwd, dps_sc(dps_mul(opw, dps_mul(dps_const(T0, M_u), invw, M_u), M_u), z_c, M_u), M_u),
                 dps_sub(KAwd, Rwd, M_u), M_u, &Twd)) return 0;
    if (!dps_div(dps_sc(Swd, zc2, M_u), dps_mul(dps_mul(omAw, omAw, M_u), omFw, M_u), M_u, &Vwd)) return 0;
    if (!dps_div(dps_mul(wd, dps_add(dps_mul(Swd, Rwd, M_u), dps_mul(Twd, Vwd, M_u), M_u), M_u),
                 dps_sc(opw, z_c, M_u), M_u, &P0d)) return 0;

    iv_t W_bar = iv_i64(0);
    for (int j = 2; j < c->K; j++) {
        if (c->w[j].lo.sign <= 0) { snprintf(err, errsz, "w_%d <= 0", j); return 0; }
        iv_t mu_j = iv_mul(z_c, P0d.d.c[j - 1]);
        W_bar = iv_add(W_bar, iv_mul(c->w[j], mu_j));
    }
    iv_t W_cap = iv_parse_rat(c->Wcap_s);
    if (bf_cmp(W_cap.lo, W_bar.hi) <= 0) {
        snprintf(err, errsz, "W_cap <= W_bar.hi"); return 0;
    }

    /* 3. Left tail, right tail, and 16 tangent-endpoint weak-LP intervals */
    iv_t z0 = iv_parse_rat(c->z0_s), kap = iv_parse_rat(c->kap_s);
    iv_t al = iv_parse_rat(c->al_s), ah = iv_parse_rat(c->ah_s), bl = iv_parse_rat(c->bl_s);
    iv_t sq14, Q0, lg1, lg2;
    if (!iv_sqrt(iv_sub(one, iv_mul(four, z0)), &sq14)) return 0;
    Q0 = iv_mul(iv_sub(one, sq14), half);
    if (!iv_log(iv_mul(iv_parse_rat("27/4"), z0), &lg1) || !iv_log(Q0, &lg2)) return 0;
    iv_t const_term = iv_sub(iv_mul(two, lg1), iv_mul(kap, lg2));
    bf_t req_B = bf_mul_rd(bf_neg(const_term.lo), half.hi, RD_UP);

    iv_t qmin = iv_parse_rat(c->qmin_s), qmax = iv_parse_rat(c->qmax_s), lqmin, lqmax;
    if (!iv_log(qmin, &lqmin) || !iv_log(qmax, &lqmax)) return 0;
    bf_t tail_lo_B = iv_neg(iv_mul(kap, lqmin)).lo;
    if (bf_cmp(tail_lo_B, req_B) <= 0) { snprintf(err, errsz, "left tail failed"); return 0; }

    iv_t om_qmQ = iv_sub(one, iv_mul(qmax, Q0)), inv_om, lg_H0m, deriv_qm;
    if (om_qmQ.lo.sign <= 0 || !iv_inv(om_qmQ, &inv_om) || !iv_log(inv_om, &lg_H0m)) {
        snprintf(err, errsz, "qmax >= 1/Q0"); return 0;
    }
    iv_div(iv_mul(qmax, Q0), om_qmQ, &tmp);
    deriv_qm = iv_mul(iv_sub(one, ah), tmp);
    if (bf_cmp(deriv_qm.lo, kap.hi) <= 0) { snprintf(err, errsz, "right tail deriv failed"); return 0; }
    bf_t tail_hi_B = iv_add(iv_neg(iv_mul(kap, lqmax)), iv_mul(iv_sub(one, ah), lg_H0m)).lo;
    if (bf_cmp(tail_hi_B, req_B) <= 0) { snprintf(err, errsz, "right tail failed"); return 0; }

    bf_t min_B = bf_min(tail_lo_B, tail_hi_B);
    rat128_t cur_q = parse_rat128(c->qmin_s), qmax_r = parse_rat128(c->qmax_s);
    for (int idx = 0; idx < c->n_ivs; idx++) {
        const lb_iv_t *iv = &c->ivs[idx];
        if (!rat128_eq(iv->qa, cur_q) || !rat128_lt(iv->qa, iv->qc) || !rat128_lt(iv->qc, iv->qb)) {
            snprintf(err, errsz, "interval tiling mismatch at %d", idx); return 0;
        }
        iv_t qa = rat128_to_iv(iv->qa), qb = rat128_to_iv(iv->qb), qc = rat128_to_iv(iv->qc);
        iv_t Hc[MAX_JM], qdHc[MAX_JM], lHc[MAX_JM], dc[MAX_JM], cl[MAX_JM], cr[MAX_JM];
        if (!eval_H_and_qdH_c(z0, qc, c->J_max, Hc, qdHc)) {
            snprintf(err, errsz, "eval_H failed at %d", idx); return 0;
        }
        iv_t rat_a, rat_b, dwa, dwb, lqa, lqb;
        iv_div(qa, qc, &rat_a); iv_div(qb, qc, &rat_b);
        if (!iv_log(rat_a, &dwa) || !iv_log(rat_b, &dwb) || !iv_log(qa, &lqa) || !iv_log(qb, &lqb)) return 0;
        for (int j = 0; j <= c->J_max; j++) {
            if (!iv_log(Hc[j], &lHc[j]) || !iv_div(qdHc[j], Hc[j], &dc[j])) return 0;
            cl[j] = iv_add(lHc[j], iv_mul(dc[j], dwa));
            cr[j] = iv_add(lHc[j], iv_mul(dc[j], dwb));
        }
        /* Check both dual_left and dual_right */
        for (int side = 0; side < 2; side++) {
            const iv_t *d = (side == 0) ? iv->dl : iv->dr;
            const iv_t *cv = (side == 0) ? cl : cr;
            iv_t lq = (side == 0) ? lqa : lqb;
            if (d[2].lo.sign < 0 || d[3].lo.sign < 0) {
                snprintf(err, errsz, "negative dual multiplier at interval %d", idx); return 0;
            }
            for (int j = 0; j <= c->J_max; j++) {
                iv_t lhs = iv_add(d[0], iv_mul(d[1], iv_i64(j)));
                if (j == 0 || j >= c->K_split) lhs = iv_add(lhs, d[2]);
                lhs = iv_sub(lhs, iv_mul(d[3], c->w[j]));
                if (bf_cmp(lhs.hi, cv[j].lo) > 0) {
                    snprintf(err, errsz, "dual LP inequality violated at interval %d j=%d", idx, j);
                    return 0;
                }
            }
            iv_t bma = iv_sub(d[1], d[0]);
            bf_t t1 = iv_mul(bma, al).lo, t2 = iv_mul(bma, ah).lo;
            iv_t val = iv_sub(iv_add(iv_add(d[0], iv_pt(bf_min(t1, t2))), iv_mul(d[2], bl)),
                              iv_mul(d[3], W_cap));
            bf_t B_end = iv_add(iv_neg(iv_mul(kap, lq)), val).lo;
            if (bf_cmp(B_end, req_B) <= 0) {
                snprintf(err, errsz, "interval %d side %d failed req_B", idx, side); return 0;
            }
            min_B = bf_min(min_B, B_end);
        }
        cur_q = iv->qb;
    }
    if (!rat128_eq(cur_q, qmax_r)) { snprintf(err, errsz, "cover does not reach q_max"); return 0; }
    *min_phi_out = bf_add_rd(const_term.lo, bf_mul_rd(bf_from_i64(2), min_B, RD_DOWN), RD_DOWN);
    if (min_phi_out->sign <= 0) { snprintf(err, errsz, "min_Phi <= 0"); return 0; }
    return 1;
}

static long long elapsed_ms(struct timespec a, struct timespec b) {
    return (long long)(b.tv_sec - a.tv_sec) * 1000LL + (long long)(b.tv_nsec - a.tv_nsec) / 1000000LL;
}

int main(void) {
    struct timespec t0, t1, t2, t3;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    aut_t A = build_ub_automaton_c();
    ub_cert_t ub; parse_ub_cert("cert_30a_ub.json", &ub);
    char err[256] = "";
    if (!verify_ub_c(&A, &ub, err, sizeof(err))) {
        fprintf(stderr, "FAIL PART I (UB): %s\n", err); return 1;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    iv_t prod_iv = iv_mul(iv_parse_rat(ub.lam_s), iv_parse_rat(ub.mu_s));
    char b_prod[64]; bf_to_dec(prod_iv.hi, 10, b_prod, sizeof(b_prod));
    printf("[PASS] PART I (UPPER BOUND) verified in %lldms (C11 ZERO FLOATS):\n", elapsed_ms(t0, t1));
    printf("       Automaton: %d states, %d exact __int128 Collatz-Wielandt inequalities\n", A.ns, A.nineq);
    printf("       Krawczyk:  %d boxes on [0, %s], C_30a <= %s < %s < 13.1245\n",
           ub.nboxes, ub.z0_s, b_prod, ub.claimed_s);

    lb_cert_t lb; parse_lb_cert("cert_30a_lb.json", &lb);
    bf_t min_phi = bf_zero();
    if (!verify_lb_c(&lb, &min_phi, err, sizeof(err))) {
        fprintf(stderr, "FAIL PART II (LB): %s\n", err); return 1;
    }
    clock_gettime(CLOCK_MONOTONIC, &t2);
    char b_phi[64]; bf_to_dec(min_phi, 10, b_phi, sizeof(b_phi));
    printf("\n[PASS] PART II (LOWER BOUND) verified in %lldms (C11 ZERO FLOATS):\n", elapsed_ms(t1, t2));
    printf("       Rouche + r(0) + mu_1..mu_12 + left/right tails + %d weak-LP intervals\n", lb.n_ivs);
    printf("       Global min Phi(z0) >= %s > 0  =>  C_30a >= %s = 10.4561\n", b_phi, lb.claimed_s);

    /* PART III: 10 Adversarial Tamper Controls (5 UB + 5 LB) */
    int passed = 0, total = 10;
    printf("\n[PASS] PART III (C11 ADVERSARIAL TAMPER SUITE: 10/10):\n");
    #define RUN_TAMPER(name, expr) do { \
        err[0] = '\0'; \
        int ok = (expr); \
        if (ok) { fprintf(stderr, "TAMPER NOT REJECTED: %s\n", name); return 1; } \
        printf("       [REJECTED] %s -> %s\n", name, err); \
        passed++; \
    } while(0)

    { ub_cert_t t = ub; strcpy(t.lam_s, "22500209/10000000");
      RUN_TAMPER("UB-1: tighten lam_hi below spectral radius", verify_ub_c(&A, &t, err, sizeof(err))); }
    { ub_cert_t t = ub; t.v[100] = 0;
      RUN_TAMPER("UB-2: non-positive v[100]=0", verify_ub_c(&A, &t, err, sizeof(err))); }
    { ub_cert_t t = ub; t.boxes[5].z_hi.num = t.boxes[5].z_hi.num * 1000000LL - 1; t.boxes[5].z_hi.den *= 1000000LL;
      RUN_TAMPER("UB-3: introduce gap between Krawczyk boxes", verify_ub_c(&A, &t, err, sizeof(err))); }
    { ub_cert_t t = ub; t.boxes[38].z_hi = parse_rat128("171438/1000000");
      strcpy(t.z0_s, "171438/1000000"); strcpy(t.mu_s, "1000000/171438");
      RUN_TAMPER("UB-4: push z0 past singularity", verify_ub_c(&A, &t, err, sizeof(err))); }
    { ub_cert_t t = ub; strcpy(t.claimed_s, "131244/10000");
      RUN_TAMPER("UB-5: claim fake UB 13.1244", verify_ub_c(&A, &t, err, sizeof(err))); }

    { lb_cert_t t = lb; strcpy(t.Wcap_s, "129276/10000000");
      RUN_TAMPER("LB-1: set W_cap below W_bar", verify_lb_c(&t, &min_phi, err, sizeof(err))); }
    { lb_cert_t t = lb; t.ivs[5].dl[0] = iv_add(t.ivs[5].dl[0], iv_parse_rat("1/10000"));
      RUN_TAMPER("LB-2: violate weak-LP dual inequality", verify_lb_c(&t, &min_phi, err, sizeof(err))); }
    { lb_cert_t t = lb; t.ivs[2].dr[2] = iv_parse_rat("-1/1000");
      RUN_TAMPER("LB-3: negative dual multiplier s0 < 0", verify_lb_c(&t, &min_phi, err, sizeof(err))); }
    { lb_cert_t t = lb; memmove(&t.ivs[4], &t.ivs[5], (size_t)(t.n_ivs - 5) * sizeof(lb_iv_t)); t.n_ivs--;
      RUN_TAMPER("LB-4: delete interval 4 leaving gap", verify_lb_c(&t, &min_phi, err, sizeof(err))); }
    { lb_cert_t t = lb; strcpy(t.z0_s, "10000/104600"); strcpy(t.claimed_s, "104600/10000");
      RUN_TAMPER("LB-5: claim fake LB 10.46", verify_lb_c(&t, &min_phi, err, sizeof(err))); }

    clock_gettime(CLOCK_MONOTONIC, &t3);
    printf("\nALL C11 CHECKS PASSED (%d/%d tampers rejected) IN %lldms (ZERO HARDWARE FLOATS)!\n",
           passed, total, elapsed_ms(t0, t3));
    free(A.off); free(A.edges);
    return 0;
}
