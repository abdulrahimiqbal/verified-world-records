/*
 * c10b_verify_c99.c — Independent Zero-Dependency, ZERO-FLOAT ISO C99 Verifier
 * for Constant 10b (Complex Grothendieck Constant K_G^C Upper Bound).
 *
 * Uses self-contained 160-bit Q64.96 signed fixed-point outward-rounded interval
 * arithmetic (5 x uint32_t limbs: 96 fractional bits, 64 integer bits; ZERO float,
 * ZERO double, ZERO <math.h>, ZERO <fenv.h>, completely immune to FMA or platform
 * libm/rounding-mode quirks).
 *
 * Verifies every certificate check from first principles:
 *   1. Exact Machin-formula pi and integer-isqrt sqrt(pi) to 2^-96 precision.
 *   2. Exact branch weight simplex (strictly positive integers summing to weight_den).
 *   3. Every RealRho branch: exact rational ||P||_1 <= 1, outward-rounded series
 *      q_0..q_{R-1}, and exact Cauchy circle cover on |s| = cauchy_R over [0, pi].
 *   4. Every SmoothZeroQuad branch: exact orthogonality Re(cf[0]*conj(cg[0])) == 0,
 *      unconditional disk proof |F(sqrt(t))|^2 <= 1, |G(sqrt(t))|^2 <= 1 on [0, inf)
 *      (analytic tail on [t_cut, inf) + adaptive dyadic bisection on [0, t_cut]),
 *      exact closed-form Laguerre-Gaussian series q_0..q_{R-1}, and exact closed-form
 *      Eulerian infinite geometric tail sum_{n>=R} |q_n|.
 *   5. Final margin M_lo = Q_0^lo - sum_{n=1}^{R-1} |Q_n|^hi - sum w_i T_i^hi > 0,
 *      proving 1 / M_lo < claimed_upper_bound < 1404896966811419 / 10^15 ([Tir2026-10b-v2]).
 *   6. 10/10 planted-error adversarial negative controls (--self-test).
 *
 * Compile:
 *   cc -O3 -std=c99 -Wall -Wextra -Werror c10b_verify_c99.c -o c10b_verify_c99
 *   cc -O1 -g -std=c99 -Wall -Wextra -Werror -fsanitize=address,undefined c10b_verify_c99.c -o c10b_verify_c99_san
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * 1. Exact 160-bit Q64.96 Signed Fixed-Point Arithmetic (5 x uint32_t limbs)
 *    Value = (neg ? -1 : +1) * (sum_{i=0..4} w[i] * 2^{32*i}) / 2^96
 * ============================================================================ */

#define NLIMBS 5
#define FLIMBS 3 /* 3 * 32 = 96 fractional bits; 2 * 32 = 64 integer bits */

typedef struct {
    int neg;            /* 0 for >= 0, 1 for < 0 (canonical: zero has neg=0) */
    uint32_t w[NLIMBS]; /* little-endian limbs */
} fp_t;

typedef struct {
    fp_t lo;
    fp_t hi;
} iv_t;

typedef struct {
    iv_t re;
    iv_t im;
} civ_t;

typedef struct {
    int64_t num;
    int64_t den;
} rat_t;

static int g_overflow_flag = 0;

static void u160_zero(uint32_t a[NLIMBS]) {
    for (int i = 0; i < NLIMBS; i++) a[i] = 0;
}

static int u160_is_zero(const uint32_t a[NLIMBS]) {
    for (int i = 0; i < NLIMBS; i++) if (a[i] != 0) return 0;
    return 1;
}

static int u160_cmp(const uint32_t a[NLIMBS], const uint32_t b[NLIMBS]) {
    for (int i = NLIMBS - 1; i >= 0; i--) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
    }
    return 0;
}

static void u160_add(uint32_t dst[NLIMBS], const uint32_t a[NLIMBS], const uint32_t b[NLIMBS]) {
    uint64_t carry = 0;
    for (int i = 0; i < NLIMBS; i++) {
        uint64_t s = (uint64_t)a[i] + (uint64_t)b[i] + carry;
        dst[i] = (uint32_t)s;
        carry = s >> 32;
    }
    if (carry) g_overflow_flag = 1;
}

/* Requires a >= b */
static void u160_sub(uint32_t dst[NLIMBS], const uint32_t a[NLIMBS], const uint32_t b[NLIMBS]) {
    uint64_t borrow = 0;
    for (int i = 0; i < NLIMBS; i++) {
        uint64_t av = a[i];
        uint64_t bv = (uint64_t)b[i] + borrow;
        if (av >= bv) {
            dst[i] = (uint32_t)(av - bv);
            borrow = 0;
        } else {
            dst[i] = (uint32_t)(((uint64_t)1 << 32) + av - bv);
            borrow = 1;
        }
    }
}

static void u160_inc(uint32_t a[NLIMBS]) {
    uint64_t carry = 1;
    for (int i = 0; i < NLIMBS && carry; i++) {
        uint64_t s = (uint64_t)a[i] + carry;
        a[i] = (uint32_t)s;
        carry = s >> 32;
    }
    if (carry) g_overflow_flag = 1;
}

static void u160_shr1(uint32_t dst[NLIMBS], const uint32_t a[NLIMBS], int *lost) {
    uint32_t carry = 0;
    *lost = (int)(a[0] & 1u);
    for (int i = NLIMBS - 1; i >= 0; i--) {
        uint32_t cur = a[i];
        dst[i] = (cur >> 1) | (carry << 31);
        carry = cur & 1u;
    }
}

static void u160_shl1(uint32_t dst[NLIMBS], const uint32_t a[NLIMBS]) {
    uint32_t carry = 0;
    for (int i = 0; i < NLIMBS; i++) {
        uint32_t cur = a[i];
        dst[i] = (cur << 1) | carry;
        carry = cur >> 31;
    }
    if (carry) g_overflow_flag = 1;
}

/* Divide 160-bit unsigned integer by uint64_t d > 0; returns remainder. */
static uint64_t u160_div_u64(uint32_t q[NLIMBS], const uint32_t a[NLIMBS], uint64_t d) {
    /* Bit-by-bit long division: simple, 100% overflow-free for any uint64_t d > 0. */
    u160_zero(q);
    /* Wait: for d > 2^63 we use 128-bit emulated remainder (hi, lo). */
    uint64_t r_hi = 0, r_lo = 0;
    for (int bit = NLIMBS * 32 - 1; bit >= 0; bit--) {
        uint32_t b = (a[bit >> 5] >> (bit & 31)) & 1u;
        r_hi = (r_hi << 1) | (r_lo >> 63);
        r_lo = (r_lo << 1) | (uint64_t)b;
        if (r_hi > 0 || r_lo >= d) {
            if (r_lo < d) r_hi -= 1;
            r_lo -= d;
            q[bit >> 5] |= ((uint32_t)1 << (bit & 31));
        }
    }
    return r_lo;
}

/* Exact Q64.96 magnitude multiply: dst = floor((a * b) / 2^96), sets *rem_nz if any lower bit nonzero */
static void u160_mul_q96(uint32_t dst[NLIMBS], const uint32_t a[NLIMBS], const uint32_t b[NLIMBS], int *rem_nz) {
    uint32_t p[2 * NLIMBS];
    for (int i = 0; i < 2 * NLIMBS; i++) p[i] = 0;
    for (int i = 0; i < NLIMBS; i++) {
        uint64_t carry = 0;
        uint64_t ai = a[i];
        if (ai == 0) continue;
        for (int j = 0; j < NLIMBS; j++) {
            uint64_t cur = (uint64_t)p[i + j] + ai * (uint64_t)b[j] + carry;
            p[i + j] = (uint32_t)cur;
            carry = cur >> 32;
        }
        p[i + NLIMBS] = (uint32_t)carry;
    }
    int nz = 0;
    for (int i = 0; i < FLIMBS; i++) if (p[i] != 0) nz = 1;
    for (int i = 0; i < NLIMBS; i++) dst[i] = p[i + FLIMBS];
    for (int i = FLIMBS + NLIMBS; i < 2 * NLIMBS; i++) if (p[i] != 0) g_overflow_flag = 1;
    *rem_nz = nz;
}

/* Exact Q64.96 magnitude divide: dst = floor((a * 2^96) / b), sets *rem_nz if remainder nonzero */
static void u160_div_q96(uint32_t dst[NLIMBS], const uint32_t a[NLIMBS], const uint32_t b[NLIMBS], int *rem_nz) {
    /* Dividend is a << 96 (8 limbs = 256 bits). Standard binary long division with 6-limb remainder. */
    uint32_t num[NLIMBS + FLIMBS];
    for (int i = 0; i < FLIMBS; i++) num[i] = 0;
    for (int i = 0; i < NLIMBS; i++) num[i + FLIMBS] = a[i];

    uint32_t rem[NLIMBS + 1];
    for (int i = 0; i <= NLIMBS; i++) rem[i] = 0;
    u160_zero(dst);

    for (int bit = (NLIMBS + FLIMBS) * 32 - 1; bit >= 0; bit--) {
        uint32_t in_b = (num[bit >> 5] >> (bit & 31)) & 1u;
        uint32_t carry = in_b;
        for (int i = 0; i <= NLIMBS; i++) {
            uint32_t nxt = rem[i] >> 31;
            rem[i] = (rem[i] << 1) | carry;
            carry = nxt;
        }
        /* Compare rem >= b */
        int ge = (rem[NLIMBS] > 0) ? 1 : (u160_cmp(rem, b) >= 0);
        if (ge) {
            uint64_t borrow = 0;
            for (int i = 0; i < NLIMBS; i++) {
                uint64_t rv = rem[i];
                uint64_t bv = (uint64_t)b[i] + borrow;
                if (rv >= bv) { rem[i] = (uint32_t)(rv - bv); borrow = 0; }
                else { rem[i] = (uint32_t)(((uint64_t)1 << 32) + rv - bv); borrow = 1; }
            }
            rem[NLIMBS] -= (uint32_t)borrow;
            if (bit >= NLIMBS * 32) {
                g_overflow_flag = 1;
            } else {
                dst[bit >> 5] |= ((uint32_t)1 << (bit & 31));
            }
        }
    }
    int nz = (rem[NLIMBS] != 0) || (!u160_is_zero(rem));
    *rem_nz = nz;
}

/* Exact Q64.96 integer square root: floor(sqrt(a * 2^96)), sets *rem_nz if not exact square */
static void u160_sqrt_q96(uint32_t dst[NLIMBS], const uint32_t a[NLIMBS], int *rem_nz) {
    /* Compute isqrt(N) where N = a << 96 (256 bits, 8 limbs) -> root has <= 128 bits (4 limbs) */
    uint32_t N[8];
    for (int i = 0; i < 3; i++) N[i] = 0;
    for (int i = 0; i < 5; i++) N[i + 3] = a[i];

    uint32_t rem[9], root[5];
    for (int i = 0; i < 9; i++) rem[i] = 0;
    u160_zero(root);

    for (int k = 127; k >= 0; k--) {
        /* Shift 2 bits of N into rem */
        uint32_t b1 = (N[(2 * k + 1) >> 5] >> ((2 * k + 1) & 31)) & 1u;
        uint32_t b0 = (N[(2 * k) >> 5] >> ((2 * k) & 31)) & 1u;
        uint32_t carry = (b1 << 1) | b0;
        for (int i = 0; i < 9; i++) {
            uint32_t nxt = rem[i] >> 30;
            rem[i] = (rem[i] << 2) | carry;
            carry = nxt;
        }
        /* trial = (root << 2) | 1 */
        uint32_t trial[6];
        uint32_t tc = 1;
        for (int i = 0; i < 5; i++) {
            uint32_t nxt = root[i] >> 30;
            trial[i] = (root[i] << 2) | tc;
            tc = nxt;
        }
        trial[5] = tc;

        /* Compare rem (9 limbs) >= trial (6 limbs) */
        int ge = 0;
        for (int i = 8; i >= 6; i--) if (rem[i] != 0) { ge = 1; break; }
        if (!ge) {
            ge = 1;
            for (int i = 5; i >= 0; i--) {
                if (rem[i] < trial[i]) { ge = 0; break; }
                if (rem[i] > trial[i]) { ge = 1; break; }
            }
        }
        u160_shl1(root, root);
        if (ge) {
            uint64_t borrow = 0;
            for (int i = 0; i < 6; i++) {
                uint64_t rv = rem[i];
                uint64_t tv = (uint64_t)trial[i] + borrow;
                if (rv >= tv) { rem[i] = (uint32_t)(rv - tv); borrow = 0; }
                else { rem[i] = (uint32_t)(((uint64_t)1 << 32) + rv - tv); borrow = 1; }
            }
            for (int i = 6; i < 9 && borrow; i++) {
                if (rem[i] > 0) { rem[i] -= 1; borrow = 0; }
                else { rem[i] = 0xFFFFFFFFu; borrow = 1; }
            }
            root[0] |= 1u;
        }
    }
    for (int i = 0; i < NLIMBS; i++) dst[i] = root[i];
    int nz = 0;
    for (int i = 0; i < 9; i++) if (rem[i] != 0) nz = 1;
    *rem_nz = nz;
}

static fp_t fp_zero(void) {
    fp_t z; z.neg = 0; u160_zero(z.w); return z;
}

static fp_t fp_from_i64(int64_t v) {
    fp_t z = fp_zero();
    uint64_t av;
    if (v < 0) { z.neg = 1; av = (uint64_t)(-(v + 1)) + 1u; }
    else { av = (uint64_t)v; }
    z.w[FLIMBS] = (uint32_t)av;
    z.w[FLIMBS + 1] = (uint32_t)(av >> 32);
    return z;
}

static fp_t fp_neg(fp_t a) {
    if (!u160_is_zero(a.w)) a.neg ^= 1;
    return a;
}

static int fp_cmp(fp_t a, fp_t b) {
    if (a.neg != b.neg) return a.neg ? -1 : 1;
    int c = u160_cmp(a.w, b.w);
    return a.neg ? -c : c;
}

static fp_t fp_min(fp_t a, fp_t b) { return fp_cmp(a, b) <= 0 ? a : b; }
static fp_t fp_max(fp_t a, fp_t b) { return fp_cmp(a, b) >= 0 ? a : b; }

static fp_t fp_add(fp_t a, fp_t b) {
    fp_t r = fp_zero();
    if (a.neg == b.neg) {
        r.neg = a.neg;
        u160_add(r.w, a.w, b.w);
    } else {
        int c = u160_cmp(a.w, b.w);
        if (c == 0) return r;
        if (c > 0) { r.neg = a.neg; u160_sub(r.w, a.w, b.w); }
        else { r.neg = b.neg; u160_sub(r.w, b.w, a.w); }
    }
    if (u160_is_zero(r.w)) r.neg = 0;
    return r;
}

static fp_t fp_sub(fp_t a, fp_t b) { return fp_add(a, fp_neg(b)); }

/* Round direction: dir = -1 (floor / toward -inf), dir = +1 (ceil / toward +inf) */
static fp_t fp_mul_dir(fp_t a, fp_t b, int dir) {
    fp_t r = fp_zero();
    if (u160_is_zero(a.w) || u160_is_zero(b.w)) return r;
    int rem = 0;
    u160_mul_q96(r.w, a.w, b.w, &rem);
    r.neg = a.neg ^ b.neg;
    if (rem) {
        if (dir > 0 && !r.neg) u160_inc(r.w);
        else if (dir < 0 && r.neg) u160_inc(r.w);
    }
    if (u160_is_zero(r.w)) r.neg = 0;
    return r;
}

static fp_t fp_div_dir(fp_t a, fp_t b, int dir) {
    fp_t r = fp_zero();
    if (u160_is_zero(a.w)) return r;
    int rem = 0;
    u160_div_q96(r.w, a.w, b.w, &rem);
    r.neg = a.neg ^ b.neg;
    if (rem) {
        if (dir > 0 && !r.neg) u160_inc(r.w);
        else if (dir < 0 && r.neg) u160_inc(r.w);
    }
    if (u160_is_zero(r.w)) r.neg = 0;
    return r;
}

static fp_t fp_div_u64_dir(fp_t a, uint64_t d, int dir) {
    fp_t r = fp_zero();
    if (u160_is_zero(a.w)) return r;
    uint64_t rem = u160_div_u64(r.w, a.w, d);
    r.neg = a.neg;
    if (rem) {
        if (dir > 0 && !r.neg) u160_inc(r.w);
        else if (dir < 0 && r.neg) u160_inc(r.w);
    }
    if (u160_is_zero(r.w)) r.neg = 0;
    return r;
}

/* ============================================================================
 * 2. Outward-Rounded Interval Operations on iv_t and civ_t
 * ============================================================================ */

static iv_t iv_zero(void) { iv_t z = {fp_zero(), fp_zero()}; return z; }
static iv_t iv_one(void) { fp_t o = fp_from_i64(1); iv_t r = {o, o}; return r; }
static iv_t iv_from_i64(int64_t v) { fp_t f = fp_from_i64(v); iv_t r = {f, f}; return r; }

static iv_t iv_from_rat(rat_t q) {
    fp_t n = fp_from_i64(q.num);
    iv_t r;
    r.lo = fp_div_u64_dir(n, (uint64_t)q.den, -1);
    r.hi = fp_div_u64_dir(n, (uint64_t)q.den, +1);
    return r;
}

static iv_t iv_add(iv_t a, iv_t b) { iv_t r = {fp_add(a.lo, b.lo), fp_add(a.hi, b.hi)}; return r; }
static iv_t iv_sub(iv_t a, iv_t b) { iv_t r = {fp_sub(a.lo, b.hi), fp_sub(a.hi, b.lo)}; return r; }
static iv_t iv_neg(iv_t a) { iv_t r = {fp_neg(a.hi), fp_neg(a.lo)}; return r; }

static iv_t iv_mul(iv_t a, iv_t b) {
    fp_t l0 = fp_mul_dir(a.lo, b.lo, -1), l1 = fp_mul_dir(a.lo, b.hi, -1);
    fp_t l2 = fp_mul_dir(a.hi, b.lo, -1), l3 = fp_mul_dir(a.hi, b.hi, -1);
    fp_t h0 = fp_mul_dir(a.lo, b.lo, +1), h1 = fp_mul_dir(a.lo, b.hi, +1);
    fp_t h2 = fp_mul_dir(a.hi, b.lo, +1), h3 = fp_mul_dir(a.hi, b.hi, +1);
    iv_t r;
    r.lo = fp_min(fp_min(l0, l1), fp_min(l2, l3));
    r.hi = fp_max(fp_max(h0, h1), fp_max(h2, h3));
    return r;
}

static iv_t iv_sqr(iv_t a) {
    iv_t r;
    if (!a.lo.neg) {
        r.lo = fp_mul_dir(a.lo, a.lo, -1);
        r.hi = fp_mul_dir(a.hi, a.hi, +1);
    } else if (a.hi.neg) {
        r.lo = fp_mul_dir(a.hi, a.hi, -1);
        r.hi = fp_mul_dir(a.lo, a.lo, +1);
    } else {
        fp_t m = fp_max(fp_neg(a.lo), a.hi);
        r.lo = fp_zero();
        r.hi = fp_mul_dir(m, m, +1);
    }
    return r;
}

static iv_t iv_div_pos(iv_t a, iv_t b) {
    /* Requires b.lo > 0 */
    fp_t l0 = fp_div_dir(a.lo, b.lo, -1), l1 = fp_div_dir(a.lo, b.hi, -1);
    fp_t l2 = fp_div_dir(a.hi, b.lo, -1), l3 = fp_div_dir(a.hi, b.hi, -1);
    fp_t h0 = fp_div_dir(a.lo, b.lo, +1), h1 = fp_div_dir(a.lo, b.hi, +1);
    fp_t h2 = fp_div_dir(a.hi, b.lo, +1), h3 = fp_div_dir(a.hi, b.hi, +1);
    iv_t r;
    r.lo = fp_min(fp_min(l0, l1), fp_min(l2, l3));
    r.hi = fp_max(fp_max(h0, h1), fp_max(h2, h3));
    return r;
}

static iv_t iv_sqrt(iv_t a) {
    iv_t r = iv_zero();
    int rem_lo = 0, rem_hi = 0;
    u160_sqrt_q96(r.lo.w, a.lo.w, &rem_lo);
    u160_sqrt_q96(r.hi.w, a.hi.w, &rem_hi);
    if (rem_hi) u160_inc(r.hi.w);
    return r;
}

static fp_t iv_abs_hi(iv_t a) {
    fp_t x = a.lo; x.neg = 0;
    fp_t y = a.hi; y.neg = 0;
    return fp_max(x, y);
}

static iv_t iv_pow_nat(iv_t a, int k) {
    iv_t res = iv_one(), base = a;
    while (k > 0) {
        if (k & 1) res = iv_mul(res, base);
        k >>= 1;
        if (k > 0) base = iv_sqr(base);
    }
    return res;
}

static civ_t civ_add(civ_t a, civ_t b) { civ_t r = {iv_add(a.re, b.re), iv_add(a.im, b.im)}; return r; }
static civ_t civ_mul(civ_t a, civ_t b) {
    civ_t r;
    r.re = iv_sub(iv_mul(a.re, b.re), iv_mul(a.im, b.im));
    r.im = iv_add(iv_mul(a.re, b.im), iv_mul(a.im, b.re));
    return r;
}
static civ_t civ_sqr(civ_t a) {
    civ_t r;
    r.re = iv_sub(iv_sqr(a.re), iv_sqr(a.im));
    iv_t p = iv_mul(a.re, a.im);
    r.im = iv_add(p, p);
    return r;
}

static void fp_print_dec(fp_t a, int digits) {
    if (a.neg && !u160_is_zero(a.w)) putchar('-');
    uint64_t whole = ((uint64_t)a.w[FLIMBS + 1] << 32) | (uint64_t)a.w[FLIMBS];
    printf("%llu.", (unsigned long long)whole);
    uint32_t frac[FLIMBS];
    for (int i = 0; i < FLIMBS; i++) frac[i] = a.w[i];
    for (int d = 0; d < digits; d++) {
        uint64_t carry = 0;
        for (int i = 0; i < FLIMBS; i++) {
            uint64_t v = (uint64_t)frac[i] * 10u + carry;
            frac[i] = (uint32_t)v;
            carry = v >> 32;
        }
        putchar((int)('0' + carry));
    }
}

/* ============================================================================
 * 3. Elementary Transcendental Enclosures (Machin pi, exp(-y), cos/sin)
 * ============================================================================ */

static iv_t iv_div_u64(iv_t a, uint64_t d) {
    iv_t r;
    r.lo = fp_div_u64_dir(a.lo, d, -1);
    r.hi = fp_div_u64_dir(a.hi, d, +1);
    return r;
}

static iv_t atan_inv_int_iv(uint64_t m, int pairs) {
    iv_t sum = iv_zero();
    uint64_t m2 = m * m;
    iv_t inv_pow = iv_div_u64(iv_one(), m);
    for (int k = 0; k < 2 * pairs; k++) {
        iv_t term = iv_div_u64(inv_pow, (uint64_t)(2 * k + 1));
        if ((k & 1) == 0) sum = iv_add(sum, term);
        else sum = iv_sub(sum, term);
        inv_pow = iv_div_u64(inv_pow, m2);
    }
    iv_t rem = iv_div_u64(inv_pow, (uint64_t)(4 * pairs + 1));
    sum.hi = fp_add(sum.hi, rem.hi);
    return sum;
}

static void compute_pi_sqrt_pi(iv_t *pi_out, iv_t *sqrt_pi_out) {
    iv_t a5 = atan_inv_int_iv(5, 22);
    iv_t a239 = atan_inv_int_iv(239, 9);
    iv_t p = iv_sub(iv_mul(iv_from_i64(16), a5), iv_mul(iv_from_i64(4), a239));
    *pi_out = p;
    *sqrt_pi_out = iv_sqrt(p);
}

static iv_t exp_neg_small_pt(fp_t u) {
    /* Exact alternating series for 0 <= u <= 1/2 */
    iv_t u_iv = {u, u};
    iv_t sum = iv_one();
    iv_t term = iv_one();
    const int M = 18;
    for (int j = 1; j <= 2 * M; j++) {
        term = iv_div_u64(iv_mul(term, u_iv), (uint64_t)j);
        if (j & 1) sum = iv_sub(sum, term);
        else sum = iv_add(sum, term);
    }
    iv_t nxt = iv_div_u64(iv_mul(term, u_iv), (uint64_t)(2 * M + 1));
    sum.lo = fp_sub(sum.lo, nxt.hi);
    if (sum.lo.neg) sum.lo = fp_zero();
    return sum;
}

static iv_t exp_neg_point(fp_t y) {
    if (u160_is_zero(y.w)) return iv_one();
    fp_t half = fp_zero();
    half.w[FLIMBS - 1] = 0x80000000u; /* 0.5 */
    fp_t u_lo = y, u_hi = y;
    int k_halve = 0;
    while (fp_cmp(u_hi, half) > 0) {
        int l1 = 0, l2 = 0;
        u160_shr1(u_lo.w, u_lo.w, &l1);
        u160_shr1(u_hi.w, u_hi.w, &l2);
        if (l2) u160_inc(u_hi.w);
        k_halve++;
    }
    iv_t lo_e = exp_neg_small_pt(u_hi);
    iv_t hi_e = exp_neg_small_pt(u_lo);
    iv_t res = {lo_e.lo, hi_e.hi};
    for (int i = 0; i < k_halve; i++) res = iv_sqr(res);
    return res;
}

static iv_t exp_neg_iv(iv_t y) {
    iv_t a = exp_neg_point(y.hi);
    iv_t b = exp_neg_point(y.lo);
    iv_t r = {a.lo, b.hi};
    return r;
}

static void cos_sin_first_quad_pt(fp_t x, iv_t *c_out, iv_t *s_out) {
    iv_t x_iv = {x, x};
    iv_t x2 = iv_sqr(x_iv);
    iv_t c = iv_one(), s = x_iv;
    iv_t tc = iv_one(), ts = x_iv;
    const int M = 16;
    for (int k = 1; k <= 2 * M; k++) {
        tc = iv_div_u64(iv_mul(tc, x2), (uint64_t)(2 * k - 1) * (uint64_t)(2 * k));
        ts = iv_div_u64(iv_mul(ts, x2), (uint64_t)(2 * k) * (uint64_t)(2 * k + 1));
        if (k & 1) { c = iv_sub(c, tc); s = iv_sub(s, ts); }
        else { c = iv_add(c, tc); s = iv_add(s, ts); }
    }
    iv_t nc = iv_div_u64(iv_mul(tc, x2), (uint64_t)(4 * M + 1) * (uint64_t)(4 * M + 2));
    iv_t ns = iv_div_u64(iv_mul(ts, x2), (uint64_t)(4 * M + 2) * (uint64_t)(4 * M + 3));
    c.lo = fp_sub(c.lo, nc.hi);
    s.lo = fp_sub(s.lo, ns.hi);
    *c_out = c;
    *s_out = s;
}

/* ============================================================================
 * 4. Minimal Strict Exact-JSON Parser (rejects float literals!)
 * ============================================================================ */

typedef enum { J_NULL, J_BOOL, J_INT, J_STR, J_ARR, J_OBJ } jtype_t;

typedef struct jval_s {
    jtype_t type;
    int64_t ival;
    char *sval;
    struct jval_s **items;
    char **keys;
    size_t len;
    size_t cap;
} jval_t;

typedef struct {
    const char *s;
    size_t pos;
    int err;
} jpar_t;

static void jfree(jval_t *v) {
    if (!v) return;
    free(v->sval);
    if (v->items) {
        for (size_t i = 0; i < v->len; i++) {
            jfree(v->items[i]);
            if (v->keys) free(v->keys[i]);
        }
        free(v->items);
        free(v->keys);
    }
    free(v);
}

static void jskip(jpar_t *p) {
    while (p->s[p->pos] && isspace((unsigned char)p->s[p->pos])) p->pos++;
}

static char *jparse_str_raw(jpar_t *p) {
    jskip(p);
    if (p->s[p->pos] != '"') { p->err = 1; return NULL; }
    p->pos++;
    size_t cap = 64, len = 0;
    char *buf = (char *)malloc(cap);
    while (p->s[p->pos] && p->s[p->pos] != '"') {
        char c = p->s[p->pos++];
        if (c == '\\') {
            c = p->s[p->pos++];
            if (!c) { free(buf); p->err = 1; return NULL; }
        }
        if (len + 2 >= cap) { cap *= 2; buf = (char *)realloc(buf, cap); }
        buf[len++] = c;
    }
    if (p->s[p->pos] != '"') { free(buf); p->err = 1; return NULL; }
    p->pos++;
    buf[len] = '\0';
    return buf;
}

static jval_t *jparse_val(jpar_t *p);

static jval_t *jparse_val(jpar_t *p) {
    jskip(p);
    char c = p->s[p->pos];
    if (!c) { p->err = 1; return NULL; }
    if (c == '"') {
        jval_t *v = (jval_t *)calloc(1, sizeof(jval_t));
        v->type = J_STR;
        v->sval = jparse_str_raw(p);
        return v;
    }
    if (c == '[') {
        p->pos++;
        jval_t *v = (jval_t *)calloc(1, sizeof(jval_t));
        v->type = J_ARR;
        jskip(p);
        if (p->s[p->pos] == ']') { p->pos++; return v; }
        while (!p->err) {
            jval_t *it = jparse_val(p);
            if (!it) { jfree(v); return NULL; }
            if (v->len == v->cap) {
                v->cap = v->cap ? v->cap * 2 : 8;
                v->items = (jval_t **)realloc(v->items, v->cap * sizeof(jval_t *));
            }
            v->items[v->len++] = it;
            jskip(p);
            if (p->s[p->pos] == ',') { p->pos++; continue; }
            if (p->s[p->pos] == ']') { p->pos++; return v; }
            p->err = 1; jfree(v); return NULL;
        }
        jfree(v); return NULL;
    }
    if (c == '{') {
        p->pos++;
        jval_t *v = (jval_t *)calloc(1, sizeof(jval_t));
        v->type = J_OBJ;
        jskip(p);
        if (p->s[p->pos] == '}') { p->pos++; return v; }
        while (!p->err) {
            char *k = jparse_str_raw(p);
            if (!k) { jfree(v); return NULL; }
            jskip(p);
            if (p->s[p->pos] != ':') { free(k); p->err = 1; jfree(v); return NULL; }
            p->pos++;
            jval_t *it = jparse_val(p);
            if (!it) { free(k); jfree(v); return NULL; }
            if (v->len == v->cap) {
                v->cap = v->cap ? v->cap * 2 : 8;
                v->items = (jval_t **)realloc(v->items, v->cap * sizeof(jval_t *));
                v->keys = (char **)realloc(v->keys, v->cap * sizeof(char *));
            }
            v->keys[v->len] = k;
            v->items[v->len] = it;
            v->len++;
            jskip(p);
            if (p->s[p->pos] == ',') { p->pos++; continue; }
            if (p->s[p->pos] == '}') { p->pos++; return v; }
            p->err = 1; jfree(v); return NULL;
        }
        jfree(v); return NULL;
    }
    if (strncmp(p->s + p->pos, "true", 4) == 0) {
        p->pos += 4; jval_t *v = (jval_t *)calloc(1, sizeof(jval_t)); v->type = J_BOOL; v->ival = 1; return v;
    }
    if (strncmp(p->s + p->pos, "false", 5) == 0) {
        p->pos += 5; jval_t *v = (jval_t *)calloc(1, sizeof(jval_t)); v->type = J_BOOL; v->ival = 0; return v;
    }
    if (strncmp(p->s + p->pos, "null", 4) == 0) {
        p->pos += 4; jval_t *v = (jval_t *)calloc(1, sizeof(jval_t)); v->type = J_NULL; return v;
    }
    if (c == '-' || isdigit((unsigned char)c)) {
        int neg = 0;
        if (c == '-') { neg = 1; p->pos++; }
        if (!isdigit((unsigned char)p->s[p->pos])) { p->err = 1; return NULL; }
        uint64_t val = 0;
        while (isdigit((unsigned char)p->s[p->pos])) {
            val = val * 10u + (uint64_t)(p->s[p->pos++] - '0');
        }
        if (p->s[p->pos] == '.' || p->s[p->pos] == 'e' || p->s[p->pos] == 'E') {
            /* Strictly reject float literals! */
            p->err = 2;
            return NULL;
        }
        jval_t *v = (jval_t *)calloc(1, sizeof(jval_t));
        v->type = J_INT;
        v->ival = neg ? -(int64_t)val : (int64_t)val;
        return v;
    }
    p->err = 1;
    return NULL;
}

static jval_t *jobj_get(const jval_t *obj, const char *key) {
    if (!obj || obj->type != J_OBJ) return NULL;
    for (size_t i = 0; i < obj->len; i++) {
        if (strcmp(obj->keys[i], key) == 0) return obj->items[i];
    }
    return NULL;
}

static int parse_rat_str(const char *s, rat_t *out) {
    if (!s || !*s) return 0;
    const char *p = s;
    int neg = 0;
    if (*p == '-') { neg = 1; p++; }
    if (!isdigit((unsigned char)*p)) return 0;
    int64_t num = 0;
    while (isdigit((unsigned char)*p)) {
        if (num > 900000000000000000LL) return 0;
        num = num * 10 + (*p - '0');
        p++;
    }
    int64_t den = 1;
    if (*p == '/') {
        p++;
        if (!isdigit((unsigned char)*p)) return 0;
        den = 0;
        while (isdigit((unsigned char)*p)) {
            if (den > 900000000000000000LL) return 0;
            den = den * 10 + (*p - '0');
            p++;
        }
        if (den <= 0) return 0;
    }
    if (*p != '\0') return 0; /* rejects '.', 'e', etc. */
    out->num = neg ? -num : num;
    out->den = den;
    return 1;
}

static int parse_rat_val(const jval_t *v, rat_t *out) {
    if (!v) return 0;
    if (v->type == J_INT) { out->num = v->ival; out->den = 1; return 1; }
    if (v->type == J_STR) return parse_rat_str(v->sval, out);
    return 0;
}

/* ============================================================================
 * 5. Certificate Data Model & Verification Engine
 * ============================================================================ */

#define MAX_R 1024
#define MAX_P_TERMS 64
#define MAX_LAMS 16
#define MAX_BASIS 80

typedef struct {
    int kind; /* 0 = RealRho, 1 = SmoothZeroQuad, 2 = DMono */
    char name[64];
    int64_t weight_num;
    /* RealRho */
    int n_terms;
    int exps[MAX_P_TERMS];
    rat_t coeffs[MAX_P_TERMS];
    rat_t cauchy_R;
    int cauchy_segments;
    /* DMono: P(s) = -a * s^k */
    int dm_k;
    rat_t dm_a;
    /* SmoothZeroQuad */
    int n_lams;
    rat_t lams[MAX_LAMS];
    int n_powers;
    int powers[4];
    int nb;
    rat_t cf_re[MAX_BASIS], cf_im[MAX_BASIS];
    rat_t cg_re[MAX_BASIS], cg_im[MAX_BASIS];
    rat_t t_cut;
} branch_t;

typedef struct {
    int R;
    rat_t claimed_ub;
    int64_t weight_den;
    int n_branches;
    branch_t *branches;
} cert_t;

static int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a ? a : 1;
}

static int load_cert_from_json(const jval_t *root, cert_t *c, char *err, size_t err_sz) {
    memset(c, 0, sizeof(*c));
    jval_t *js = jobj_get(root, "schema");
    if (!js || js->type != J_STR || strcmp(js->sval, "c10b-grothendieck-smooth-zeroquad-v1") != 0) {
        snprintf(err, err_sz, "invalid schema"); return 0;
    }
    jval_t *jR = jobj_get(root, "R");
    if (!jR || jR->type != J_INT || jR->ival < 100 || jR->ival > MAX_R) {
        snprintf(err, err_sz, "invalid R"); return 0;
    }
    c->R = (int)jR->ival;
    if (!parse_rat_val(jobj_get(root, "claimed_upper_bound"), &c->claimed_ub)) {
        snprintf(err, err_sz, "invalid claimed_upper_bound"); return 0;
    }
    jval_t *jwd = jobj_get(root, "weight_den");
    if (!jwd || jwd->type != J_INT || jwd->ival <= 0) {
        snprintf(err, err_sz, "invalid weight_den"); return 0;
    }
    c->weight_den = jwd->ival;
    jval_t *jbrs = jobj_get(root, "branches");
    if (!jbrs || jbrs->type != J_ARR || jbrs->len == 0) {
        snprintf(err, err_sz, "missing branches"); return 0;
    }
    c->n_branches = (int)jbrs->len;
    c->branches = (branch_t *)calloc((size_t)c->n_branches, sizeof(branch_t));
    for (int i = 0; i < c->n_branches; i++) {
        jval_t *jb = jbrs->items[i];
        branch_t *b = &c->branches[i];
        jval_t *jk = jobj_get(jb, "kind");
        jval_t *jn = jobj_get(jb, "name");
        jval_t *jw = jobj_get(jb, "weight_num");
        if (!jk || jk->type != J_STR || !jw || jw->type != J_INT) {
            snprintf(err, err_sz, "branch %d missing kind/weight_num", i); return 0;
        }
        b->weight_num = jw->ival;
        if (jn && jn->type == J_STR) snprintf(b->name, sizeof(b->name), "%s", jn->sval);
        if (strcmp(jk->sval, "RealRho") == 0) {
            b->kind = 0;
            jval_t *jP = jobj_get(jb, "P");
            if (!jP || jP->type != J_OBJ || jP->len == 0 || jP->len > MAX_P_TERMS) {
                snprintf(err, err_sz, "branch %d invalid P", i); return 0;
            }
            b->n_terms = (int)jP->len;
            for (size_t t = 0; t < jP->len; t++) {
                char *endp = NULL;
                long ex = strtol(jP->keys[t], &endp, 10);
                if (!endp || *endp != '\0' || ex < 0 || ex >= c->R) {
                    snprintf(err, err_sz, "branch %d bad exponent", i); return 0;
                }
                b->exps[t] = (int)ex;
                if (!parse_rat_val(jP->items[t], &b->coeffs[t])) {
                    snprintf(err, err_sz, "branch %d bad P coeff (float/malformed)", i); return 0;
                }
            }
            if (!parse_rat_val(jobj_get(jb, "cauchy_R"), &b->cauchy_R)) {
                snprintf(err, err_sz, "branch %d bad cauchy_R", i); return 0;
            }
            jval_t *jcs = jobj_get(jb, "cauchy_segments");
            b->cauchy_segments = (jcs && jcs->type == J_INT) ? (int)jcs->ival : 256;
        } else if (strcmp(jk->sval, "DMono") == 0) {
            b->kind = 2;
            jval_t *jk_dm = jobj_get(jb, "k");
            if (!jk_dm || jk_dm->type != J_INT || jk_dm->ival < 1) {
                snprintf(err, err_sz, "branch %d bad DMono k", i); return 0;
            }
            b->dm_k = (int)jk_dm->ival;
            if (!parse_rat_val(jobj_get(jb, "a"), &b->dm_a)) {
                snprintf(err, err_sz, "branch %d bad DMono a", i); return 0;
            }
        } else if (strcmp(jk->sval, "SmoothZeroQuad") == 0) {
            b->kind = 1;
            jval_t *jl = jobj_get(jb, "lams");
            jval_t *jp = jobj_get(jb, "powers");
            if (!jl || jl->type != J_ARR || jl->len == 0 || jl->len > MAX_LAMS ||
                !jp || jp->type != J_ARR || jp->len == 0 || jp->len > 4) {
                snprintf(err, err_sz, "branch %d invalid lams/powers", i); return 0;
            }
            b->n_lams = (int)jl->len;
            for (int k = 0; k < b->n_lams; k++) {
                if (!parse_rat_val(jl->items[k], &b->lams[k])) {
                    snprintf(err, err_sz, "branch %d bad lam", i); return 0;
                }
            }
            b->n_powers = (int)jp->len;
            for (int k = 0; k < b->n_powers; k++) {
                if (jp->items[k]->type != J_INT) { snprintf(err, err_sz, "bad power"); return 0; }
                b->powers[k] = (int)jp->items[k]->ival;
            }
            b->nb = 1 + b->n_lams * b->n_powers;
            if (b->nb > MAX_BASIS) { snprintf(err, err_sz, "nb exceeds MAX_BASIS"); return 0; }
            jval_t *jfr = jobj_get(jb, "cf_re"), *jfi = jobj_get(jb, "cf_im");
            jval_t *jgr = jobj_get(jb, "cg_re"), *jgi = jobj_get(jb, "cg_im");
            if (!jfr || !jfi || !jgr || !jgi ||
                (int)jfr->len != b->nb || (int)jfi->len != b->nb ||
                (int)jgr->len != b->nb || (int)jgi->len != b->nb) {
                snprintf(err, err_sz, "branch %d cf/cg length mismatch", i); return 0;
            }
            for (int k = 0; k < b->nb; k++) {
                if (!parse_rat_val(jfr->items[k], &b->cf_re[k]) ||
                    !parse_rat_val(jfi->items[k], &b->cf_im[k]) ||
                    !parse_rat_val(jgr->items[k], &b->cg_re[k]) ||
                    !parse_rat_val(jgi->items[k], &b->cg_im[k])) {
                    snprintf(err, err_sz, "branch %d bad cf/cg rational", i); return 0;
                }
            }
            jval_t *jtc = jobj_get(jb, "t_cut");
            if (jtc) {
                if (!parse_rat_val(jtc, &b->t_cut)) { snprintf(err, err_sz, "bad t_cut"); return 0; }
            } else {
                b->t_cut.num = 400; b->t_cut.den = 1;
            }
        } else {
            snprintf(err, err_sz, "branch %d unknown kind %s", i, jk->sval); return 0;
        }
    }
    return 1;
}

typedef struct {
    int n_seg;
    fp_t delta_hi;
    iv_t *cos_arr;
    iv_t *sin_arr;
} trig_tbl_t;

static void build_trig_tbl(trig_tbl_t *tbl, int n_seg, iv_t pi_iv) {
    tbl->n_seg = n_seg;
    tbl->cos_arr = (iv_t *)malloc((size_t)n_seg * sizeof(iv_t));
    tbl->sin_arr = (iv_t *)malloc((size_t)n_seg * sizeof(iv_t));
    tbl->delta_hi = fp_div_u64_dir(pi_iv.hi, (uint64_t)(2 * n_seg), +1);
    u160_inc(tbl->delta_hi.w); u160_inc(tbl->delta_hi.w);
    int half = n_seg / 2;
    for (int i = 0; i < n_seg; i++) {
        int64_t m_num = 2 * i + 1;
        uint64_t m_den = (uint64_t)(2 * n_seg);
        fp_t th_lo = fp_div_u64_dir(fp_mul_dir(fp_from_i64(m_num), pi_iv.lo, -1), m_den, -1);
        fp_t th_hi = fp_div_u64_dir(fp_mul_dir(fp_from_i64(m_num), pi_iv.hi, +1), m_den, +1);
        iv_t cos_iv, sin_iv;
        if (i < half) {
            iv_t cl, sl, ch, sh;
            cos_sin_first_quad_pt(th_lo, &cl, &sl);
            cos_sin_first_quad_pt(th_hi, &ch, &sh);
            cos_iv.lo = ch.lo; cos_iv.hi = cl.hi;
            sin_iv.lo = sl.lo; sin_iv.hi = sh.hi;
        } else {
            fp_t phi_lo = fp_sub(pi_iv.lo, th_hi); if (phi_lo.neg) phi_lo = fp_zero();
            fp_t phi_hi = fp_sub(pi_iv.hi, th_lo);
            iv_t cl, sl, ch, sh;
            cos_sin_first_quad_pt(phi_lo, &cl, &sl);
            cos_sin_first_quad_pt(phi_hi, &ch, &sh);
            cos_iv.lo = fp_neg(cl.hi); cos_iv.hi = fp_neg(ch.lo);
            sin_iv.lo = sl.lo; sin_iv.hi = sh.hi;
        }
        tbl->cos_arr[i] = cos_iv;
        tbl->sin_arr[i] = sin_iv;
    }
}

static civ_t civ_pow_nat(civ_t base, int k) {
    civ_t res = {iv_one(), iv_zero()};
    while (k > 0) {
        if (k & 1) res = civ_mul(res, base);
        k >>= 1;
        if (k > 0) base = civ_sqr(base);
    }
    return res;
}

static int verify_real_rho(const branch_t *b, int R, const iv_t *alpha_iv, iv_t pi_iv,
                           const trig_tbl_t *tbl256, const trig_tbl_t *tbl512,
                           iv_t *q_out, fp_t *tail_hi_out, char *err, size_t err_sz) {
    /* 1. Exact rational L1 <= 1 check via common denominator */
    int64_t lcm_d = 1;
    for (int t = 0; t < b->n_terms; t++) {
        int64_t g = gcd64(lcm_d, b->coeffs[t].den);
        if (lcm_d / g > 1000000000000000LL / b->coeffs[t].den) {
            /* Fallback: outward-rounded Q64.96 upper bound check on L1 */
            lcm_d = -1; break;
        }
        lcm_d = (lcm_d / g) * b->coeffs[t].den;
    }
    if (lcm_d > 0) {
        int64_t l1_num = 0;
        for (int t = 0; t < b->n_terms; t++) {
            int64_t an = b->coeffs[t].num < 0 ? -b->coeffs[t].num : b->coeffs[t].num;
            l1_num += an * (lcm_d / b->coeffs[t].den);
        }
        if (l1_num > lcm_d) {
            snprintf(err, err_sz, "RealRho ||P||_1 > 1"); return 0;
        }
    } else {
        fp_t l1_hi = fp_zero();
        for (int t = 0; t < b->n_terms; t++) {
            iv_t cv = iv_from_rat(b->coeffs[t]);
            l1_hi = fp_add(l1_hi, iv_abs_hi(cv));
        }
        if (fp_cmp(l1_hi, fp_from_i64(1)) > 0) {
            snprintf(err, err_sz, "RealRho ||P||_1 > 1 (iv)"); return 0;
        }
    }

    /* 2. Outward-rounded q_n = sum_{m=0}^n alpha_m [s^{n-m}] P(s)^{2m+1} */
    iv_t c_iv[MAX_P_TERMS];
    for (int t = 0; t < b->n_terms; t++) c_iv[t] = iv_from_rat(b->coeffs[t]);

    iv_t P2[MAX_R];
    for (int i = 0; i < R; i++) P2[i] = iv_zero();
    for (int t1 = 0; t1 < b->n_terms; t1++) {
        for (int t2 = 0; t2 < b->n_terms; t2++) {
            int k = b->exps[t1] + b->exps[t2];
            if (k < R) P2[k] = iv_add(P2[k], iv_mul(c_iv[t1], c_iv[t2]));
        }
    }
    int p2_idx[MAX_R], n_p2 = 0;
    for (int i = 0; i < R; i++) {
        if (!u160_is_zero(P2[i].lo.w) || !u160_is_zero(P2[i].hi.w)) p2_idx[n_p2++] = i;
    }

    iv_t cur[MAX_R], nxt[MAX_R];
    for (int i = 0; i < R; i++) { cur[i] = iv_zero(); q_out[i] = iv_zero(); }
    for (int t = 0; t < b->n_terms; t++) cur[b->exps[t]] = iv_add(cur[b->exps[t]], c_iv[t]);

    for (int m = 0; m < R; m++) {
        iv_t am = alpha_iv[m];
        int lim = R - m;
        for (int j = 0; j < lim; j++) {
            if (!u160_is_zero(cur[j].lo.w) || !u160_is_zero(cur[j].hi.w)) {
                q_out[m + j] = iv_add(q_out[m + j], iv_mul(am, cur[j]));
            }
        }
        if (m + 1 < R) {
            int nlim = R - m - 1;
            for (int j = 0; j < nlim; j++) nxt[j] = iv_zero();
            for (int j = 0; j < nlim; j++) {
                if (u160_is_zero(cur[j].lo.w) && u160_is_zero(cur[j].hi.w)) continue;
                for (int u = 0; u < n_p2; u++) {
                    int jj = j + p2_idx[u];
                    if (jj < nlim) nxt[jj] = iv_add(nxt[jj], iv_mul(cur[j], P2[p2_idx[u]]));
                }
            }
            for (int j = 0; j < nlim; j++) cur[j] = nxt[j];
        }
    }

    /* 3. Rigorous Cauchy circle cover on |s| = cauchy_R over [0, pi] */
    if (b->cauchy_R.num <= b->cauchy_R.den || b->cauchy_segments < 32 || (b->cauchy_segments & 1)) {
        snprintf(err, err_sz, "invalid cauchy_R or cauchy_segments"); return 0;
    }
    iv_t R_iv = iv_from_rat(b->cauchy_R);
    int max_k = 0;
    for (int t = 0; t < b->n_terms; t++) if (b->exps[t] > max_k) max_k = b->exps[t];
    iv_t R_pows[MAX_P_TERMS];
    fp_t M_P_hi = fp_zero();
    for (int t = 0; t < b->n_terms; t++) {
        R_pows[t] = iv_pow_nat(R_iv, b->exps[t]);
        fp_t term_hi = fp_mul_dir(iv_abs_hi(c_iv[t]), R_pows[t].hi, +1);
        M_P_hi = fp_add(M_P_hi, term_hi);
    }

    int n_seg = b->cauchy_segments;
    trig_tbl_t dyn_tbl = {0, fp_zero(), NULL, NULL};
    const trig_tbl_t *tbl = NULL;
    if (n_seg == 256 && tbl256) tbl = tbl256;
    else if (n_seg == 512 && tbl512) tbl = tbl512;
    else { build_trig_tbl(&dyn_tbl, n_seg, pi_iv); tbl = &dyn_tbl; }

    fp_t one_fp = fp_from_i64(1);
    fp_t neg_one_fp = fp_from_i64(-1);
    fp_t d_min = one_fp;

    for (int i = 0; i < n_seg; i++) {
        iv_t c0 = tbl->cos_arr[i];
        iv_t s0 = tbl->sin_arr[i];
        civ_t e1_pt = {c0, s0};
        iv_t c1_box = {fp_max(neg_one_fp, fp_sub(c0.lo, tbl->delta_hi)), fp_min(one_fp, fp_add(c0.hi, tbl->delta_hi))};
        iv_t s1_box = {fp_max(neg_one_fp, fp_sub(s0.lo, tbl->delta_hi)), fp_min(one_fp, fp_add(s0.hi, tbl->delta_hi))};
        civ_t s_pt = {iv_mul(R_iv, c1_box), iv_mul(R_iv, s1_box)};

        civ_t P_val = {iv_zero(), iv_zero()};
        for (int t = 0; t < b->n_terms; t++) {
            iv_t rv = iv_mul(c_iv[t], R_pows[t]);
            civ_t ep0 = civ_pow_nat(e1_pt, b->exps[t]);
            fp_t pad = fp_mul_dir(fp_from_i64(b->exps[t]), tbl->delta_hi, +1);
            iv_t ep_re = {fp_max(neg_one_fp, fp_sub(ep0.re.lo, pad)), fp_min(one_fp, fp_add(ep0.re.hi, pad))};
            iv_t ep_im = {fp_max(neg_one_fp, fp_sub(ep0.im.lo, pad)), fp_min(one_fp, fp_add(ep0.im.hi, pad))};
            civ_t term = {iv_mul(rv, ep_re), iv_mul(rv, ep_im)};
            P_val = civ_add(P_val, term);
        }
        civ_t z_val = civ_mul(s_pt, civ_sqr(P_val));
        fp_t lb1 = fp_zero();
        if (fp_cmp(z_val.re.hi, fp_zero()) <= 0) lb1 = one_fp;
        else if (fp_cmp(z_val.re.hi, one_fp) < 0) lb1 = fp_sub(one_fp, z_val.re.hi);

        fp_t lb2 = fp_zero();
        fp_t y_lo_abs = fp_zero();
        if (fp_cmp(z_val.im.lo, fp_zero()) > 0) y_lo_abs = z_val.im.lo;
        else if (fp_cmp(z_val.im.hi, fp_zero()) < 0) y_lo_abs = fp_neg(z_val.im.hi);
        if (!u160_is_zero(y_lo_abs.w)) {
            iv_t z2 = iv_add(iv_sqr(z_val.re), iv_sqr(z_val.im));
            fp_t z_hi = iv_sqrt(z2).hi;
            if (!u160_is_zero(z_hi.w)) lb2 = fp_div_dir(y_lo_abs, z_hi, -1);
        }
        fp_t d_box = fp_max(lb1, lb2);
        if (fp_cmp(d_box, fp_zero()) <= 0) {
            free(dyn_tbl.cos_arr); free(dyn_tbl.sin_arr);
            snprintf(err, err_sz, "Cauchy circle crosses [1, inf) at seg %d", i); return 0;
        }
        if (fp_cmp(d_box, d_min) < 0) d_min = d_box;
    }
    free(dyn_tbl.cos_arr); free(dyn_tbl.sin_arr);
    (void)max_k;

    iv_t d_iv = {d_min, d_min};
    iv_t sqd = iv_sqrt(d_iv);
    if (u160_is_zero(sqd.lo.w)) { snprintf(err, err_sz, "zero sqrt(d_seg)"); return 0; }
    /* Use (1/R)^{R-1} <= 1 so high powers never overflow Q64.96! */
    iv_t inv_R = iv_div_pos(iv_one(), R_iv);
    iv_t inv_R_pow = iv_pow_nat(inv_R, R - 1);
    iv_t R_m1 = iv_sub(R_iv, iv_one());
    iv_t denom = iv_mul(sqd, R_m1);
    iv_t num = iv_mul(iv_div_u64(pi_iv, 4u), iv_mul((iv_t){M_P_hi, M_P_hi}, inv_R_pow));
    iv_t t_iv = iv_div_pos(num, denom);
    *tail_hi_out = t_iv.hi;
    return 1;
}

typedef struct {
    fp_t a;
    fp_t b;
    int dep;
} box_t;

static int verify_smooth_zeroquad(const branch_t *b, int R, const iv_t *psi_const_iv,
                                  iv_t sqrt_pi_iv, iv_t *q_out, fp_t *tail_hi_out,
                                  int *n_boxes_out, char *err, size_t err_sz) {
    /* 1. EXACT orthogonality check: cf_re[0]*cg_re[0] + cf_im[0]*cg_im[0] == 0 */
    /* Using exact int64 cross-multiplication (denominators <= 10^9) */
    __int128 lhs_re = (__int128)b->cf_re[0].num * b->cg_re[0].num * b->cf_im[0].den * b->cg_im[0].den;
    __int128 lhs_im = (__int128)b->cf_im[0].num * b->cg_im[0].num * b->cf_re[0].den * b->cg_re[0].den;
    if (lhs_re + lhs_im != 0) {
        snprintf(err, err_sz, "SmoothZeroQuad orthogonality Re(cf0*conj(cg0)) != 0"); return 0;
    }

    int p_max = 0;
    for (int j = 0; j < b->n_powers; j++) {
        if (b->powers[j] < 0 || b->powers[j] > 3) { snprintf(err, err_sz, "bad SZQ power"); return 0; }
        if (b->powers[j] > p_max) p_max = b->powers[j];
    }
    iv_t lam_iv[MAX_LAMS];
    fp_t lam_min_lo = fp_from_i64(1000000);
    for (int i = 0; i < b->n_lams; i++) {
        if (b->lams[i].num <= 0) { snprintf(err, err_sz, "nonpositive lam"); return 0; }
        lam_iv[i] = iv_from_rat(b->lams[i]);
        if (fp_cmp(lam_iv[i].lo, lam_min_lo) < 0) lam_min_lo = lam_iv[i].lo;
    }

    /* 2a. Infinite t-tail [t_cut, inf): require t_cut > (p_max + 0.5) / lam_min */
    iv_t t_cut_iv = iv_from_rat(b->t_cut);
    iv_t peak_iv = iv_div_pos(iv_from_rat((rat_t){2 * p_max + 1, 2}), (iv_t){lam_min_lo, lam_min_lo});
    if (fp_cmp(t_cut_iv.lo, peak_iv.hi) <= 0) {
        snprintf(err, err_sz, "t_cut not strictly past peak"); return 0;
    }

    iv_t cfr[MAX_BASIS], cfi[MAX_BASIS], cgr[MAX_BASIS], cgi[MAX_BASIS];
    fp_t cf_abs[MAX_BASIS], cg_abs[MAX_BASIS];
    for (int k = 0; k < b->nb; k++) {
        cfr[k] = iv_from_rat(b->cf_re[k]); cfi[k] = iv_from_rat(b->cf_im[k]);
        cgr[k] = iv_from_rat(b->cg_re[k]); cgi[k] = iv_from_rat(b->cg_im[k]);
        cf_abs[k] = iv_sqrt(iv_add(iv_sqr(cfr[k]), iv_sqr(cfi[k]))).hi;
        cg_abs[k] = iv_sqrt(iv_add(iv_sqr(cgr[k]), iv_sqr(cgi[k]))).hi;
    }

    fp_t sqT_hi = iv_sqrt(t_cut_iv).hi;
    fp_t tf_hi = cf_abs[0], tg_hi = cg_abs[0];
    int kidx = 1;
    for (int i = 0; i < b->n_lams; i++) {
        fp_t e_hi = exp_neg_iv(iv_mul(lam_iv[i], t_cut_iv)).hi;
        for (int j = 0; j < b->n_powers; j++) {
            fp_t tp_hi = iv_pow_nat(t_cut_iv, b->powers[j]).hi;
            fp_t b_hi = fp_mul_dir(sqT_hi, fp_mul_dir(tp_hi, e_hi, +1), +1);
            tf_hi = fp_add(tf_hi, fp_mul_dir(cf_abs[kidx], b_hi, +1));
            tg_hi = fp_add(tg_hi, fp_mul_dir(cg_abs[kidx], b_hi, +1));
            kidx++;
        }
    }
    fp_t one_fp = fp_from_i64(1);
    if (fp_cmp(tf_hi, one_fp) > 0 || fp_cmp(tg_hi, one_fp) > 0) {
        snprintf(err, err_sz, "SZQ disk tail > 1 on [t_cut, inf)"); return 0;
    }

    /* 2b. Compact t in [0, t_cut] <=> u = sqrt(t) in [0, U_cut] via 2nd-order Taylor
     * scalar centered form on S_F(u) = |F(u)|^2 and S_G(u) = |G(u)|^2! */
    iv_t two_lam[MAX_LAMS], four_lam2[MAX_LAMS];
    for (int i = 0; i < b->n_lams; i++) {
        two_lam[i] = iv_add(lam_iv[i], lam_iv[i]);
        four_lam2[i] = iv_sqr(two_lam[i]);
    }
    fp_t U_cut_hi = iv_sqrt(t_cut_iv).hi;
    u160_inc(U_cut_hi.w); /* strictly guarantees U_cut^2 >= t_cut */

    box_t *stack = (box_t *)malloc(1024 * sizeof(box_t));
    size_t sp = 0, scap = 1024;
    rat_t seed_u[9] = {{0,1},{1,4},{1,2},{1,1},{2,1},{4,1},{8,1},{14,1},{1000,1}};
    fp_t prev_pt = fp_zero();
    for (int s = 1; s < 9; s++) {
        fp_t nxt_pt = (s == 8) ? U_cut_hi : iv_from_rat(seed_u[s]).hi;
        if (fp_cmp(nxt_pt, U_cut_hi) > 0) nxt_pt = U_cut_hi;
        if (fp_cmp(nxt_pt, prev_pt) > 0) {
            stack[sp].a = prev_pt; stack[sp].b = nxt_pt; stack[sp].dep = 0; sp++;
            prev_pt = nxt_pt;
        }
    }
    int n_boxes = 0;
    while (sp > 0) {
        box_t bx = stack[--sp];
        fp_t mid = fp_add(bx.a, bx.b); int lm = 0; u160_shr1(mid.w, mid.w, &lm);
        fp_t h_hi = fp_max(fp_sub(mid, bx.a), fp_sub(bx.b, mid));
        iv_t h_iv = {fp_zero(), h_hi};
        iv_t mh_iv = {fp_neg(h_hi), h_hi};
        fp_t h2_half = fp_mul_dir(h_hi, h_hi, +1); u160_shr1(h2_half.w, h2_half.w, &lm); if (lm) u160_inc(h2_half.w);

        /* Point evaluation of F, F', G, G' at midpoint mid */
        iv_t u0_iv = {mid, mid};
        iv_t u0p[10]; u0p[0] = iv_one(); u0p[1] = u0_iv;
        for (int pw = 2; pw <= 2 * p_max + 2; pw++) u0p[pw] = iv_mul(u0p[pw - 1], u0_iv);
        iv_t fr0 = cfr[0], fi0 = cfi[0], gr0 = cgr[0], gi0 = cgi[0];
        iv_t dfr0 = iv_zero(), dfi0 = iv_zero(), dgr0 = iv_zero(), dgi0 = iv_zero();
        int k = 1;
        for (int i = 0; i < b->n_lams; i++) {
            iv_t e0 = exp_neg_iv(iv_mul(lam_iv[i], u0p[2]));
            for (int j = 0; j < b->n_powers; j++) {
                int p = b->powers[j];
                iv_t b0 = iv_mul(u0p[2 * p + 1], e0);
                iv_t b1 = iv_mul(iv_sub(iv_mul(iv_from_i64(2 * p + 1), u0p[2 * p]),
                                        iv_mul(two_lam[i], u0p[2 * p + 2])), e0);
                fr0 = iv_add(fr0, iv_mul(cfr[k], b0)); fi0 = iv_add(fi0, iv_mul(cfi[k], b0));
                gr0 = iv_add(gr0, iv_mul(cgr[k], b0)); gi0 = iv_add(gi0, iv_mul(cgi[k], b0));
                dfr0 = iv_add(dfr0, iv_mul(cfr[k], b1)); dfi0 = iv_add(dfi0, iv_mul(cfi[k], b1));
                dgr0 = iv_add(dgr0, iv_mul(cgr[k], b1)); dgi0 = iv_add(dgi0, iv_mul(cgi[k], b1));
                k++;
            }
        }
        iv_t sf0 = iv_add(iv_sqr(fr0), iv_sqr(fi0));
        iv_t sg0 = iv_add(iv_sqr(gr0), iv_sqr(gi0));
        if (fp_cmp(sf0.lo, one_fp) > 0 || fp_cmp(sg0.lo, one_fp) > 0) {
            free(stack); snprintf(err, err_sz, "SZQ disk bound VIOLATED (>1)"); return 0;
        }

        /* Interval evaluation of F', F'', G', G'' on [bx.a, bx.b] */
        iv_t uI = {bx.a, bx.b};
        iv_t uIp[10]; uIp[0] = iv_one(); uIp[1] = uI;
        for (int pw = 2; pw <= 2 * p_max + 3; pw++) uIp[pw] = iv_mul(uIp[pw - 1], uI);
        iv_t dfrI = iv_zero(), dfiI = iv_zero(), dgrI = iv_zero(), dgiI = iv_zero();
        iv_t d2frI = iv_zero(), d2fiI = iv_zero(), d2grI = iv_zero(), d2giI = iv_zero();
        k = 1;
        for (int i = 0; i < b->n_lams; i++) {
            iv_t eI = exp_neg_iv(iv_mul(lam_iv[i], uIp[2]));
            for (int j = 0; j < b->n_powers; j++) {
                int p = b->powers[j];
                iv_t b1 = iv_mul(iv_sub(iv_mul(iv_from_i64(2 * p + 1), uIp[2 * p]),
                                        iv_mul(two_lam[i], uIp[2 * p + 2])), eI);
                iv_t ta = (p == 0) ? iv_zero() : iv_mul(iv_from_i64(2 * p * (2 * p + 1)), uIp[2 * p - 1]);
                iv_t tb = iv_mul(iv_mul(iv_from_i64(4 * p + 3), two_lam[i]), uIp[2 * p + 1]);
                iv_t tc = iv_mul(four_lam2[i], uIp[2 * p + 3]);
                iv_t b2 = iv_mul(iv_add(iv_sub(ta, tb), tc), eI);
                dfrI = iv_add(dfrI, iv_mul(cfr[k], b1)); dfiI = iv_add(dfiI, iv_mul(cfi[k], b1));
                dgrI = iv_add(dgrI, iv_mul(cgr[k], b1)); dgiI = iv_add(dgiI, iv_mul(cgi[k], b1));
                d2frI = iv_add(d2frI, iv_mul(cfr[k], b2)); d2fiI = iv_add(d2fiI, iv_mul(cfi[k], b2));
                d2grI = iv_add(d2grI, iv_mul(cgr[k], b2)); d2giI = iv_add(d2giI, iv_mul(cgi[k], b2));
                k++;
            }
        }
        iv_t frT = iv_add(fr0, iv_mul(dfrI, mh_iv)), fiT = iv_add(fi0, iv_mul(dfiI, mh_iv));
        iv_t grT = iv_add(gr0, iv_mul(dgrI, mh_iv)), giT = iv_add(gi0, iv_mul(dgiI, mh_iv));
        iv_t dsf0 = iv_add(iv_mul(fr0, dfr0), iv_mul(fi0, dfi0));
        fp_t dsf0_abs = fp_add(iv_abs_hi(dsf0), iv_abs_hi(dsf0));
        iv_t dsg0 = iv_add(iv_mul(gr0, dgr0), iv_mul(gi0, dgi0));
        fp_t dsg0_abs = fp_add(iv_abs_hi(dsg0), iv_abs_hi(dsg0));
        iv_t d2sf = iv_add(iv_add(iv_sqr(dfrI), iv_sqr(dfiI)), iv_add(iv_mul(frT, d2frI), iv_mul(fiT, d2fiI)));
        fp_t d2sf_hi = fp_max(fp_zero(), fp_add(d2sf.hi, d2sf.hi));
        iv_t d2sg = iv_add(iv_add(iv_sqr(dgrI), iv_sqr(dgiI)), iv_add(iv_mul(grT, d2grI), iv_mul(giT, d2giI)));
        fp_t d2sg_hi = fp_max(fp_zero(), fp_add(d2sg.hi, d2sg.hi));

        fp_t f2_hi = fp_add(sf0.hi, fp_add(fp_mul_dir(dsf0_abs, h_iv.hi, +1), fp_mul_dir(d2sf_hi, h2_half, +1)));
        fp_t g2_hi = fp_add(sg0.hi, fp_add(fp_mul_dir(dsg0_abs, h_iv.hi, +1), fp_mul_dir(d2sg_hi, h2_half, +1)));
        if (fp_cmp(f2_hi, one_fp) <= 0 && fp_cmp(g2_hi, one_fp) <= 0) {
            n_boxes++;
        } else {
            if (bx.dep >= 22) { free(stack); snprintf(err, err_sz, "SZQ bisection max depth exceeded"); return 0; }
            if (sp + 2 >= scap) { scap *= 2; stack = (box_t *)realloc(stack, scap * sizeof(box_t)); }
            stack[sp].a = mid; stack[sp].b = bx.b; stack[sp].dep = bx.dep + 1; sp++;
            stack[sp].a = bx.a; stack[sp].b = mid; stack[sp].dep = bx.dep + 1; sp++;
        }
    }
    free(stack);
    *n_boxes_out = n_boxes;

    /* 3. Exact closed-form series q_n for n = 0..R-1 */
    iv_t pt_fr[MAX_R], pt_fi[MAX_R], pt_gr[MAX_R], pt_gi[MAX_R];
    for (int n = 0; n < R; n++) {
        pt_fr[n] = iv_zero(); pt_fi[n] = iv_zero(); pt_gr[n] = iv_zero(); pt_gi[n] = iv_zero();
    }
    int kb = 1;
    for (int i = 0; i < b->n_lams; i++) {
        iv_t lv = lam_iv[i];
        iv_t op = iv_add(iv_one(), lv);
        iv_t inv = iv_div_pos(iv_one(), op);
        iv_t r = iv_div_pos(lv, op);
        iv_t inv2 = iv_sqr(inv), inv3 = iv_mul(inv2, inv), inv4 = iv_sqr(inv2);
        iv_t inv5 = iv_mul(inv4, inv), inv6 = iv_mul(inv4, inv2), inv7 = iv_mul(inv6, inv), inv8 = iv_sqr(inv4);
        iv_t lv2 = iv_sqr(lv), lv3 = iv_mul(lv2, lv);
        iv_t r_pows[MAX_R];
        r_pows[0] = iv_one();
        for (int n = 1; n < R; n++) r_pows[n] = iv_mul(r_pows[n - 1], r);

        for (int j = 0; j < b->n_powers; j++) {
            int p = b->powers[j];
            for (int n = 0; n < R; n++) {
                iv_t pv = iv_zero();
                if (p == 0) {
                    pv = iv_mul(r_pows[n], inv2);
                } else if (p == 1) {
                    if (n == 0) pv = iv_mul(iv_from_i64(2), inv3);
                    else pv = iv_mul(iv_sub(iv_mul(iv_from_i64(2), lv), iv_from_i64(n)), iv_mul(r_pows[n - 1], inv4));
                } else if (p == 2) {
                    if (n == 0) pv = iv_mul(iv_from_i64(6), inv4);
                    else if (n == 1) pv = iv_mul(iv_sub(iv_mul(iv_from_i64(6), lv), iv_from_i64(6)), inv5);
                    else {
                        iv_t poly = iv_add(iv_sub(iv_mul(iv_from_i64(6), lv2), iv_mul(iv_from_i64(6 * n), lv)),
                                           iv_from_i64((int64_t)n * (n - 1)));
                        pv = iv_mul(poly, iv_mul(r_pows[n - 2], inv6));
                    }
                } else {
                    if (n == 0) pv = iv_mul(iv_from_i64(24), inv5);
                    else if (n == 1) pv = iv_mul(iv_sub(iv_mul(iv_from_i64(24), lv), iv_from_i64(36)), inv6);
                    else if (n == 2) pv = iv_mul(iv_add(iv_sub(iv_mul(iv_from_i64(24), lv2), iv_mul(iv_from_i64(72), lv)),
                                                        iv_from_i64(24)), inv7);
                    else {
                        iv_t poly = iv_sub(
                            iv_add(iv_sub(iv_mul(iv_from_i64(24), lv3), iv_mul(iv_from_i64(36 * n), lv2)),
                                   iv_mul(iv_from_i64((int64_t)12 * n * (n - 1)), lv)),
                            iv_from_i64((int64_t)n * (n - 1) * (n - 2)));
                        pv = iv_mul(poly, iv_mul(r_pows[n - 3], inv8));
                    }
                }
                pt_fr[n] = iv_add(pt_fr[n], iv_mul(cfr[kb], pv));
                pt_fi[n] = iv_add(pt_fi[n], iv_mul(cfi[kb], pv));
                pt_gr[n] = iv_add(pt_gr[n], iv_mul(cgr[kb], pv));
                pt_gi[n] = iv_add(pt_gi[n], iv_mul(cgi[kb], pv));
            }
            kb++;
        }
    }

    for (int n = 0; n < R; n++) {
        iv_t np1 = iv_from_i64(n + 1);
        iv_t rat_p = iv_mul(np1, iv_add(iv_mul(pt_fr[n], pt_gr[n]), iv_mul(pt_fi[n], pt_gi[n])));
        iv_t cross = iv_add(
            iv_add(iv_mul(cfr[0], pt_gr[n]), iv_mul(cfi[0], pt_gi[n])),
            iv_add(iv_mul(pt_fr[n], cgr[0]), iv_mul(pt_fi[n], cgi[0])));
        iv_t sp_p = iv_mul(np1, iv_mul(psi_const_iv[n], iv_mul(cross, sqrt_pi_iv)));
        q_out[n] = iv_add(rat_p, sp_p);
    }

    /* 4. Exact Eulerian geometric-moment infinite tail sum_{n>=R} |q_n| (ZERO truncation!) */
    iv_t r_arr[MAX_LAMS];
    fp_t pf_c[MAX_LAMS][4], pg_c[MAX_LAMS][4];
    kb = 1;
    for (int i = 0; i < b->n_lams; i++) {
        iv_t lv = lam_iv[i];
        iv_t op = iv_add(iv_one(), lv);
        iv_t inv = iv_div_pos(iv_one(), op);
        iv_t r = iv_div_pos(lv, op);
        r_arr[i] = r;
        for (int d = 0; d < 4; d++) { pf_c[i][d] = fp_zero(); pg_c[i][d] = fp_zero(); }
        for (int j = 0; j < b->n_powers; j++) {
            int p = b->powers[j];
            fp_t pc[4] = {fp_zero(), fp_zero(), fp_zero(), fp_zero()};
            if (p == 0) {
                pc[0] = iv_sqr(inv).hi;
            } else if (p == 1) {
                fp_t sc = iv_div_pos(iv_pow_nat(inv, 4), r).hi;
                pc[0] = fp_mul_dir(fp_mul_dir(fp_from_i64(2), lv.hi, +1), sc, +1);
                pc[1] = sc;
            } else if (p == 2) {
                fp_t sc = iv_div_pos(iv_pow_nat(inv, 6), iv_sqr(r)).hi;
                pc[0] = fp_mul_dir(fp_mul_dir(fp_from_i64(6), iv_sqr(lv).hi, +1), sc, +1);
                pc[1] = fp_mul_dir(fp_mul_dir(fp_from_i64(6), lv.hi, +1), sc, +1);
                pc[2] = sc;
            } else {
                fp_t sc = iv_div_pos(iv_pow_nat(inv, 8), iv_pow_nat(r, 3)).hi;
                pc[0] = fp_mul_dir(fp_mul_dir(fp_from_i64(24), iv_pow_nat(lv, 3).hi, +1), sc, +1);
                pc[1] = fp_mul_dir(fp_mul_dir(fp_from_i64(36), iv_sqr(lv).hi, +1), sc, +1);
                pc[2] = fp_mul_dir(fp_mul_dir(fp_from_i64(12), lv.hi, +1), sc, +1);
                pc[3] = sc;
            }
            for (int d = 0; d < 4; d++) {
                pf_c[i][d] = fp_add(pf_c[i][d], fp_mul_dir(cf_abs[kb], pc[d], +1));
                pg_c[i][d] = fp_add(pg_c[i][d], fp_mul_dir(cg_abs[kb], pc[d], +1));
            }
            kb++;
        }
    }

    static const int64_t binom[8][8] = {
        {1,0,0,0,0,0,0,0},{1,1,0,0,0,0,0,0},{1,2,1,0,0,0,0,0},{1,3,3,1,0,0,0,0},
        {1,4,6,4,1,0,0,0},{1,5,10,10,5,1,0,0},{1,6,15,20,15,6,1,0},{1,7,21,35,35,21,7,1}
    };
    fp_t psi_R_ub = fp_mul_dir(psi_const_iv[R - 1].hi, sqrt_pi_iv.hi, +1);
    fp_t tail_hi = fp_zero();

    /* Linear terms */
    for (int i = 0; i < b->n_lams; i++) {
        iv_t r = r_arr[i];
        iv_t omr = iv_sub(iv_one(), r);
        fp_t rR = iv_pow_nat(r, R).hi;
        fp_t S[5];
        S[0] = fp_div_dir(rR, omr.lo, +1);
        fp_t Rd_rR = rR;
        for (int d = 1; d <= 4; d++) {
            Rd_rR = fp_mul_dir(Rd_rR, fp_from_i64(R), +1);
            fp_t acc = Rd_rR;
            for (int j = 0; j < d; j++) {
                acc = fp_add(acc, fp_mul_dir(r.hi, fp_mul_dir(fp_from_i64(binom[d][j]), S[j], +1), +1));
            }
            S[d] = fp_div_dir(acc, omr.lo, +1);
        }
        for (int d = 0; d < 4; d++) {
            fp_t clin = fp_mul_dir(
                fp_add(fp_mul_dir(cf_abs[0], pg_c[i][d], +1), fp_mul_dir(cg_abs[0], pf_c[i][d], +1)),
                psi_R_ub, +1);
            tail_hi = fp_add(tail_hi, fp_mul_dir(clin, fp_add(S[d + 1], S[d]), +1));
        }
    }
    /* Quadratic cross terms */
    for (int i = 0; i < b->n_lams; i++) {
        for (int j = 0; j < b->n_lams; j++) {
            iv_t r = iv_mul(r_arr[i], r_arr[j]);
            iv_t omr = iv_sub(iv_one(), r);
            fp_t rR = iv_pow_nat(r, R).hi;
            fp_t S[8];
            S[0] = fp_div_dir(rR, omr.lo, +1);
            fp_t Rd_rR = rR;
            for (int d = 1; d <= 7; d++) {
                Rd_rR = fp_mul_dir(Rd_rR, fp_from_i64(R), +1);
                fp_t acc = Rd_rR;
                for (int u = 0; u < d; u++) {
                    acc = fp_add(acc, fp_mul_dir(r.hi, fp_mul_dir(fp_from_i64(binom[d][u]), S[u], +1), +1));
                }
                S[d] = fp_div_dir(acc, omr.lo, +1);
            }
            for (int d1 = 0; d1 < 4; d1++) {
                for (int d2 = 0; d2 < 4; d2++) {
                    fp_t cq = fp_mul_dir(pf_c[i][d1], pg_c[j][d2], +1);
                    int d = d1 + d2;
                    tail_hi = fp_add(tail_hi, fp_mul_dir(cq, fp_add(S[d + 1], S[d]), +1));
                }
            }
        }
    }
    *tail_hi_out = tail_hi;
    return 1;
}

static int verify_dmono(const branch_t *b, int R, const iv_t *alpha_iv,
                        iv_t *q_out, fp_t *tail_hi_out, char *err, size_t err_sz) {
    if (b->dm_k < 1 || b->dm_a.num <= 0 || b->dm_a.num >= b->dm_a.den) {
        snprintf(err, err_sz, "invalid DMono parameters (k>=1, 0<a<1 required)"); return 0;
    }
    for (int i = 0; i < R; i++) q_out[i] = iv_zero();
    iv_t a_iv = iv_from_rat(b->dm_a);
    iv_t a2_iv = iv_sqr(a_iv);
    iv_t ap = a_iv;
    int m = 0;
    int step = 2 * b->dm_k + 1;
    while (b->dm_k + step * m < R) {
        q_out[b->dm_k + step * m] = iv_neg(iv_mul(alpha_iv[m], ap));
        ap = iv_mul(ap, a2_iv);
        m++;
    }
    int m0 = m;
    fp_t am0_hi = (m0 < R) ? alpha_iv[m0].hi : alpha_iv[R - 1].hi;
    iv_t one_m_a2 = iv_sub(iv_one(), a2_iv);
    iv_t geom = iv_div_pos(iv_pow_nat(a_iv, 2 * m0 + 1), one_m_a2);
    *tail_hi_out = fp_mul_dir(am0_hi, geom.hi, +1);
    return 1;
}

static int verify_cert(const cert_t *c, int quiet, char *err, size_t err_sz) {
    g_overflow_flag = 0;
    /* Check claimed_ub > 1 and claimed_ub < LIVE_WR = 1404896966811419 / 10^15 */
    if (c->claimed_ub.num <= c->claimed_ub.den) {
        snprintf(err, err_sz, "claimed_upper_bound <= 1"); return 0;
    }
    if ((__int128)c->claimed_ub.num * 1000000000000000LL >= (__int128)1404896966811419LL * c->claimed_ub.den) {
        snprintf(err, err_sz, "claimed_upper_bound does not strictly beat live WR [Tir2026-10b-v2]"); return 0;
    }

    int64_t wsum = 0;
    for (int i = 0; i < c->n_branches; i++) {
        if (c->branches[i].weight_num <= 0) {
            snprintf(err, err_sz, "branch %d nonpositive weight", i); return 0;
        }
        wsum += c->branches[i].weight_num;
    }
    if (wsum != c->weight_den) {
        snprintf(err, err_sz, "weight sum mismatch"); return 0;
    }

    iv_t pi_iv, sqrt_pi_iv;
    compute_pi_sqrt_pi(&pi_iv, &sqrt_pi_iv);

    /* Exact outward-rounded Haagerup alpha_n and psi_const_n */
    iv_t alpha_iv[MAX_R], psi_const_iv[MAX_R];
    iv_t cur_a = iv_div_pos(pi_iv, iv_from_i64(4));
    iv_t cur_p = iv_from_rat((rat_t){1, 2});
    alpha_iv[0] = cur_a;
    psi_const_iv[0] = cur_p;
    for (int n = 0; n < c->R - 1; n++) {
        int64_t num_a = (int64_t)(2 * n + 1) * (2 * n + 1) * (n + 1);
        int64_t den_a = (int64_t)(2 * n + 2) * (2 * n + 2) * (n + 2);
        cur_a = iv_div_pos(iv_mul(cur_a, iv_from_i64(num_a)), iv_from_i64(den_a));
        alpha_iv[n + 1] = cur_a;
        cur_p = iv_div_pos(iv_mul(cur_p, iv_from_i64(2 * n + 1)), iv_from_i64(2 * (n + 2)));
        psi_const_iv[n + 1] = cur_p;
    }

    trig_tbl_t tbl256, tbl512;
    build_trig_tbl(&tbl256, 256, pi_iv);
    build_trig_tbl(&tbl512, 512, pi_iv);

    iv_t Q_tot[MAX_R], q_br[MAX_R];
    for (int n = 0; n < c->R; n++) Q_tot[n] = iv_zero();
    fp_t tail_tot_hi = fp_zero();
    int total_boxes = 0, n_rr = 0, n_dm = 0, n_szq = 0;

    for (int i = 0; i < c->n_branches; i++) {
        const branch_t *b = &c->branches[i];
        iv_t w_iv = iv_from_rat((rat_t){b->weight_num, c->weight_den});
        fp_t t_hi = fp_zero();
        if (b->kind == 0) {
            n_rr++;
            if (!verify_real_rho(b, c->R, alpha_iv, pi_iv, &tbl256, &tbl512, q_br, &t_hi, err, err_sz)) {
                free(tbl256.cos_arr); free(tbl256.sin_arr); free(tbl512.cos_arr); free(tbl512.sin_arr);
                return 0;
            }
        } else if (b->kind == 2) {
            n_dm++;
            if (!verify_dmono(b, c->R, alpha_iv, q_br, &t_hi, err, err_sz)) {
                free(tbl256.cos_arr); free(tbl256.sin_arr); free(tbl512.cos_arr); free(tbl512.sin_arr);
                return 0;
            }
        } else {
            n_szq++;
            int nb_loc = 0;
            if (!verify_smooth_zeroquad(b, c->R, psi_const_iv, sqrt_pi_iv, q_br, &t_hi, &nb_loc, err, err_sz)) {
                free(tbl256.cos_arr); free(tbl256.sin_arr); free(tbl512.cos_arr); free(tbl512.sin_arr);
                return 0;
            }
            total_boxes += nb_loc;
        }
        for (int n = 0; n < c->R; n++) Q_tot[n] = iv_add(Q_tot[n], iv_mul(w_iv, q_br[n]));
        tail_tot_hi = fp_add(tail_tot_hi, fp_mul_dir(w_iv.hi, t_hi, +1));
    }
    free(tbl256.cos_arr); free(tbl256.sin_arr); free(tbl512.cos_arr); free(tbl512.sin_arr);

    fp_t rem_hi = tail_tot_hi;
    for (int n = 1; n < c->R; n++) rem_hi = fp_add(rem_hi, iv_abs_hi(Q_tot[n]));
    fp_t margin_lo = fp_sub(Q_tot[0].lo, rem_hi);
    if (g_overflow_flag) { snprintf(err, err_sz, "Q64.96 fixed-point overflow detected"); return 0; }
    if (fp_cmp(margin_lo, fp_zero()) <= 0) { snprintf(err, err_sz, "nonpositive margin"); return 0; }

    /* Check claimed_ub * margin_lo > 1 */
    iv_t cl_iv = iv_from_rat(c->claimed_ub);
    fp_t prod_lo = fp_mul_dir(cl_iv.lo, margin_lo, -1);
    if (fp_cmp(prod_lo, fp_from_i64(1)) <= 0) {
        snprintf(err, err_sz, "certified 1/margin_lo >= claimed_upper_bound"); return 0;
    }

    if (!quiet) {
        fp_t ub_hi = fp_div_dir(fp_from_i64(1), margin_lo, +1);
        printf("=== C_10b ZERO-DEP ZERO-FLOAT ISO C99 (Q64.96) VERIFICATION PASSED ===\n");
        printf("  Branches verified:     %d (%d RealRho + %d DMono + %d SmoothZeroQuad)\n", c->n_branches, n_rr, n_dm, n_szq);
        printf("  Series cutoff R:       %d (160-bit Q64.96 integer interval arithmetic)\n", c->R);
        printf("  SZQ disk boxes:        %d (unconditional [0, inf) certified)\n", total_boxes);
        printf("  Certified Q_0 lower:   "); fp_print_dec(Q_tot[0].lo, 15); printf("\n");
        printf("  Certified tail upper:  "); fp_print_dec(tail_tot_hi, 18); printf("\n");
        printf("  Certified margin lo:   "); fp_print_dec(margin_lo, 15); printf("\n");
        printf("  Exact certified K_G^C: "); fp_print_dec(ub_hi, 15); printf("\n");
        printf("  Claimed upper bound:   %lld/%lld = ", (long long)c->claimed_ub.num, (long long)c->claimed_ub.den);
        fp_print_dec(cl_iv.hi, 15); printf(" (< 1.404896966811419 [Tir2026-10b-v2]!)\n");
    }
    return 1;
}

static cert_t clone_cert(const cert_t *src) {
    cert_t dst = *src;
    dst.branches = (branch_t *)malloc((size_t)src->n_branches * sizeof(branch_t));
    memcpy(dst.branches, src->branches, (size_t)src->n_branches * sizeof(branch_t));
    return dst;
}

static int run_negative_controls(const cert_t *c) {
    int rr = -1, szq = -1;
    for (int i = 0; i < c->n_branches; i++) {
        if (c->branches[i].kind == 0 && rr < 0) rr = i;
        if (c->branches[i].kind == 1 && szq < 0) szq = i;
    }
    if (rr < 0 || szq < 0) { fprintf(stderr, "Need both RealRho and SZQ for negative controls\n"); return 0; }
    printf("\n=== RUNNING 10 C99 ADVERSARIAL NEGATIVE CONTROLS ===\n");
    const char *names[10] = {
        "nc01_weight_sum_mismatch",
        "nc02_zero_weight",
        "nc03_realrho_l1_violation",
        "nc04_cauchy_singularity_crossing",
        "nc05_szq_orthogonality_leak",
        "nc06_szq_disk_violation",
        "nc07_szq_tcut_before_peak",
        "nc08_not_beating_live_wr",
        "nc09_forged_overclaimed_bound",
        "nc10_float_literal_json_rejected"
    };
    int rej = 0;
    for (int tc = 0; tc < 10; tc++) {
        char err[256] = {0};
        if (tc == 9) {
            const char *bad_json = "{\"x\": 0.123}";
            jpar_t jp = {bad_json, 0, 0};
            jval_t *jv = jparse_val(&jp);
            if (!jv && jp.err == 2) {
                rej++;
                printf("  [C99 PASS REJECT] %-34s -> float literal rejected\n", names[tc]);
            } else {
                jfree(jv);
                fprintf(stderr, "NC FAILED: %s\n", names[tc]); return 0;
            }
            continue;
        }
        cert_t bad = clone_cert(c);
        switch (tc) {
            case 0: bad.branches[rr].weight_num += 1; break;
            case 1: bad.branches[rr].weight_num = 0; break;
            case 2: bad.branches[rr].coeffs[0] = (rat_t){2, 1}; break;
            case 3: bad.branches[rr].cauchy_R = (rat_t){2, 1}; break;
            case 4: bad.branches[szq].cf_im[0] = (rat_t){1, 1000}; bad.branches[szq].cg_im[0] = (rat_t){-1, 1}; break;
            case 5: bad.branches[szq].cf_re[0] = (rat_t){11, 10}; break;
            case 6: bad.branches[szq].t_cut = (rat_t){10, 1}; break;
            case 7: bad.claimed_ub = (rat_t){140489696681142LL, 100000000000000LL}; break;
            case 8: bad.claimed_ub = (rat_t){1404890, 1000000}; break;
        }
        int ok = verify_cert(&bad, 1, err, sizeof(err));
        free(bad.branches);
        if (ok) {
            fprintf(stderr, "C99 NEGATIVE CONTROL FAILED: %s was accepted!\n", names[tc]);
            return 0;
        }
        rej++;
        printf("  [C99 PASS REJECT] %-34s -> %s\n", names[tc], err);
    }
    printf("C99 NEGATIVE CONTROLS: %d/10 REJECTED CLEANLY!\n", rej);
    return rej == 10;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <c10b_cert.json> [--self-test] [--quiet]\n", argv[0]);
        return 2;
    }
    const char *path = argv[1];
    int self_test = 0, quiet = 0;
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--self-test") == 0) self_test = 1;
        else if (strcmp(argv[i], "--quiet") == 0) quiet = 1;
    }
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", path); return 2; }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { fclose(fp); free(buf); return 2; }
    buf[sz] = '\0';
    fclose(fp);

    jpar_t jp = {buf, 0, 0};
    jval_t *root = jparse_val(&jp);
    free(buf);
    if (!root || jp.err) {
        fprintf(stderr, "JSON parse error (code=%d; float literals forbidden)\n", jp.err);
        jfree(root);
        return 1;
    }
    cert_t cert;
    char err[256] = {0};
    if (!load_cert_from_json(root, &cert, err, sizeof(err))) {
        fprintf(stderr, "Certificate load error: %s\n", err);
        jfree(root); free(cert.branches);
        return 1;
    }
    jfree(root);

    if (!verify_cert(&cert, quiet, err, sizeof(err))) {
        fprintf(stderr, "VERIFICATION FAILED: %s\n", err);
        free(cert.branches);
        return 1;
    }
    if (self_test && !run_negative_controls(&cert)) {
        free(cert.branches);
        return 1;
    }
    free(cert.branches);
    return 0;
}
