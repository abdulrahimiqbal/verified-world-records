/*
 * Standalone Zero-Dependency ISO C99 Verifier for C_50a (Quantum Max Cut).
 *
 * Independently verifies continuous-threshold commuting-circuit + automatic z>1/2
 * Bell-singlet certificates for C_50a >= claimed_lb from scratch:
 *   1. Exact 8x8 Z[i] Pauli triangle positivity identity D^* = D and D^2 = 6D.
 *   2. Exact Pythagorean tangent frame a^2 + b^2 = c^2 and parameter/weight validity.
 *   3. Exact 512-bit fixed-point (256 integer + 256 fractional bits, pure ISO C99 uint32_t
 *      limbs, ZERO external libraries) computation of:
 *        - Machin pi enclosure (16*atan(1/5) - 4*atan(1/239)),
 *        - Wallis binomial angular integrals up to R_wallis with exact geometric tail,
 *        - Exact Hermite/Laguerre Mehler-Hermite projection coefficients c0, cth, cph
 *          up to K_max with zero floating-point cancellation!
 *   4. Outward-rounded IEEE-754 interval arithmetic (nextafter) gap-free adaptive
 *      certification over the entire closed interval s in [-1, 1/3] (including exact
 *      Parseval tail remainder and exact s = -2/3 boundary check).
 *   5. Built-in 8/8 planted-error negative controls.
 *
 * Build:
 *   cc -O3 -std=c99 -Wall -Wextra -Werror -o c50a_verify_c99 c50a_verify_c99.c -lm
 *   cc -O1 -g -std=c99 -Wall -Wextra -Werror -fsanitize=address,undefined \
 *      -o c50a_verify_c99_asan c50a_verify_c99.c -lm
 */

#include <ctype.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * 1. Exact 512-bit Fixed-Point Interval Arithmetic (Pure ISO C99)
 *    Format: sign-magnitude or two's complement with 16 uint32_t limbs,
 *    FRAC_LIMBS = 8 (256 fractional bits ~ 10^-77, 256 integer bits ~ 10^77).
 * ========================================================================= */

#define NLIMBS 24
#define FRAC_LIMBS 10   /* 320 fractional bits (~96 decimal digits), 448 integer bits (~134 digits)! */

typedef struct {
    int neg;               /* 0 = non-negative, 1 = negative */
    uint32_t w[NLIMBS];    /* little-endian base 2^32 */
} FP;

typedef struct {
    FP lo;
    FP hi;
} FPIv;

static FP fp_zero(void) {
    FP r;
    r.neg = 0;
    memset(r.w, 0, sizeof(r.w));
    return r;
}

static int fp_is_zero(const FP *a) {
    for (int i = 0; i < NLIMBS; ++i)
        if (a->w[i] != 0) return 0;
    return 1;
}

static void fp_norm(FP *a) {
    if (fp_is_zero(a)) a->neg = 0;
}

static FP fp_neg(FP a) {
    if (!fp_is_zero(&a)) a.neg = !a.neg;
    return a;
}

static FP fp_from_u64(uint64_t v) {
    FP r = fp_zero();
    r.w[FRAC_LIMBS] = (uint32_t)(v & 0xFFFFFFFFu);
    r.w[FRAC_LIMBS + 1] = (uint32_t)(v >> 32);
    return r;
}

static FP fp_from_i64(int64_t v) {
    if (v < 0) {
        FP r = fp_from_u64((uint64_t)(-(v + 1)) + 1u);
        r.neg = 1;
        return r;
    }
    return fp_from_u64((uint64_t)v);
}

static int fp_cmp_mag(const FP *a, const FP *b) {
    for (int i = NLIMBS - 1; i >= 0; --i) {
        if (a->w[i] != b->w[i]) return (a->w[i] > b->w[i]) ? 1 : -1;
    }
    return 0;
}

static int fp_cmp(const FP *a, const FP *b) {
    if (a->neg != b->neg) return a->neg ? -1 : 1;
    int c = fp_cmp_mag(a, b);
    return a->neg ? -c : c;
}

static FP fp_add_mag(const FP *a, const FP *b) {
    FP r = fp_zero();
    uint64_t carry = 0;
    for (int i = 0; i < NLIMBS; ++i) {
        uint64_t s = (uint64_t)a->w[i] + b->w[i] + carry;
        r.w[i] = (uint32_t)s;
        carry = s >> 32;
    }
    return r;
}

/* Assumes |a| >= |b| */
static FP fp_sub_mag(const FP *a, const FP *b) {
    FP r = fp_zero();
    uint64_t borrow = 0;
    for (int i = 0; i < NLIMBS; ++i) {
        uint64_t av = a->w[i];
        uint64_t bv = (uint64_t)b->w[i] + borrow;
        if (av >= bv) {
            r.w[i] = (uint32_t)(av - bv);
            borrow = 0;
        } else {
            r.w[i] = (uint32_t)((1ULL << 32) + av - bv);
            borrow = 1;
        }
    }
    return r;
}

static FP fp_add(const FP *a, const FP *b) {
    if (a->neg == b->neg) {
        FP r = fp_add_mag(a, b);
        r.neg = a->neg;
        fp_norm(&r);
        return r;
    }
    int c = fp_cmp_mag(a, b);
    if (c == 0) return fp_zero();
    if (c > 0) {
        FP r = fp_sub_mag(a, b);
        r.neg = a->neg;
        fp_norm(&r);
        return r;
    } else {
        FP r = fp_sub_mag(b, a);
        r.neg = b->neg;
        fp_norm(&r);
        return r;
    }
}

static FP fp_sub(const FP *a, const FP *b) {
    FP nb = fp_neg(*b);
    return fp_add(a, &nb);
}

static FP fp_add_ulp_mag(const FP *a) {
    FP r = *a;
    uint64_t carry = 1;
    for (int i = 0; i < NLIMBS && carry; ++i) {
        uint64_t s = (uint64_t)r.w[i] + carry;
        r.w[i] = (uint32_t)s;
        carry = s >> 32;
    }
    return r;
}

static FP fp_mul_u32_exact(const FP *a, uint32_t m) {
    FP r = fp_zero();
    uint64_t carry = 0;
    for (int i = 0; i < NLIMBS; ++i) {
        uint64_t p = (uint64_t)a->w[i] * m + carry;
        r.w[i] = (uint32_t)p;
        carry = p >> 32;
    }
    r.neg = a->neg;
    fp_norm(&r);
    return r;
}

/* Divide magnitude by d > 0; returns remainder in *rem_out */
static FP fp_div_u32_mag(const FP *a, uint32_t d, uint32_t *rem_out) {
    FP r = fp_zero();
    uint64_t rem = 0;
    for (int i = NLIMBS - 1; i >= 0; --i) {
        uint64_t cur = (rem << 32) | a->w[i];
        r.w[i] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    if (rem_out) *rem_out = (uint32_t)rem;
    return r;
}

/* Multiply two non-negative magnitudes; round down in lo, round up in hi */
static void fp_mul_mag_iv(const FP *a, const FP *b, FP *lo_out, FP *hi_out) {
    uint32_t prod[2 * NLIMBS];
    memset(prod, 0, sizeof(prod));
    for (int i = 0; i < NLIMBS; ++i) {
        if (a->w[i] == 0) continue;
        uint64_t carry = 0;
        for (int j = 0; j < NLIMBS; ++j) {
            uint64_t s = (uint64_t)prod[i + j] + (uint64_t)a->w[i] * b->w[j] + carry;
            prod[i + j] = (uint32_t)s;
            carry = s >> 32;
        }
        prod[i + NLIMBS] += (uint32_t)carry;
    }
    int sticky = 0;
    for (int i = 0; i < FRAC_LIMBS; ++i)
        if (prod[i] != 0) sticky = 1;
    FP lo = fp_zero();
    for (int i = 0; i < NLIMBS; ++i)
        lo.w[i] = prod[i + FRAC_LIMBS];
    *lo_out = lo;
    *hi_out = sticky ? fp_add_ulp_mag(&lo) : lo;
}

static FPIv fpiv_exact(FP x) {
    FPIv r;
    r.lo = x;
    r.hi = x;
    return r;
}

static FPIv fpiv_add(FPIv a, FPIv b) {
    FPIv r;
    r.lo = fp_add(&a.lo, &b.lo);
    r.hi = fp_add(&a.hi, &b.hi);
    return r;
}

static FPIv fpiv_sub(FPIv a, FPIv b) {
    FPIv r;
    r.lo = fp_sub(&a.lo, &b.hi);
    r.hi = fp_sub(&a.hi, &b.lo);
    return r;
}

static FPIv fpiv_neg(FPIv a) {
    FPIv r;
    r.lo = fp_neg(a.hi);
    r.hi = fp_neg(a.lo);
    return r;
}

static FPIv fpiv_div_u32(FPIv a, uint32_t d) {
    FPIv r;
    uint32_t rem;
    /* lo: floor(a.lo / d) */
    FP qlo = fp_div_u32_mag(&a.lo, d, &rem);
    if (a.lo.neg) {
        if (rem != 0) qlo = fp_add_ulp_mag(&qlo);
        qlo.neg = 1;
        fp_norm(&qlo);
    }
    r.lo = qlo;
    /* hi: ceil(a.hi / d) */
    FP qhi = fp_div_u32_mag(&a.hi, d, &rem);
    if (a.hi.neg) {
        qhi.neg = 1;
        fp_norm(&qhi);
    } else if (rem != 0) {
        qhi = fp_add_ulp_mag(&qhi);
    }
    r.hi = qhi;
    return r;
}

static FPIv fpiv_mul_u32(FPIv a, uint32_t m) {
    FPIv r;
    r.lo = fp_mul_u32_exact(&a.lo, m);
    r.hi = fp_mul_u32_exact(&a.hi, m);
    return r;
}

static FPIv fpiv_mul_pair(const FP *a, const FP *b) {
    FP lo_m, hi_m;
    fp_mul_mag_iv(a, b, &lo_m, &hi_m);
    FPIv r;
    if (a->neg == b->neg) {
        r.lo = lo_m;
        r.hi = hi_m;
    } else {
        r.lo = fp_neg(hi_m);
        r.hi = fp_neg(lo_m);
    }
    fp_norm(&r.lo);
    fp_norm(&r.hi);
    return r;
}

static FPIv fpiv_mul(FPIv a, FPIv b) {
    FPIv p[4];
    p[0] = fpiv_mul_pair(&a.lo, &b.lo);
    p[1] = fpiv_mul_pair(&a.lo, &b.hi);
    p[2] = fpiv_mul_pair(&a.hi, &b.lo);
    p[3] = fpiv_mul_pair(&a.hi, &b.hi);
    FPIv r = p[0];
    for (int i = 1; i < 4; ++i) {
        if (fp_cmp(&p[i].lo, &r.lo) < 0) r.lo = p[i].lo;
        if (fp_cmp(&p[i].hi, &r.hi) > 0) r.hi = p[i].hi;
    }
    return r;
}

static FPIv fpiv_sq(FPIv a) {
    FP zero = fp_zero();
    if (fp_cmp(&a.lo, &zero) >= 0) {
        FP l1, h1, l2, h2;
        fp_mul_mag_iv(&a.lo, &a.lo, &l1, &h1);
        fp_mul_mag_iv(&a.hi, &a.hi, &l2, &h2);
        FPIv r;
        r.lo = l1;
        r.hi = h2;
        return r;
    }
    if (fp_cmp(&a.hi, &zero) <= 0) {
        FP l1, h1, l2, h2;
        fp_mul_mag_iv(&a.hi, &a.hi, &l1, &h1);
        fp_mul_mag_iv(&a.lo, &a.lo, &l2, &h2);
        FPIv r;
        r.lo = l1;
        r.hi = h2;
        return r;
    }
    const FP *m = (fp_cmp_mag(&a.lo, &a.hi) >= 0) ? &a.lo : &a.hi;
    FP l2, h2;
    fp_mul_mag_iv(m, m, &l2, &h2);
    FPIv r;
    r.lo = zero;
    r.hi = h2;
    return r;
}

static FPIv fpiv_rat(int64_t num, uint32_t den) {
    FPIv a = fpiv_exact(fp_from_i64(num));
    return fpiv_div_u32(a, den);
}

/* Convert FP to outward-rounded double interval (exact conservative enclosure!) */
static void fp_to_double_bounds(const FP *x, double *lo_out, double *hi_out) {
    if (fp_is_zero(x)) {
        *lo_out = 0.0;
        *hi_out = 0.0;
        return;
    }
    /* Find top nonzero limb */
    int top = NLIMBS - 1;
    while (top >= 0 && x->w[top] == 0) top--;
    /* Accumulate top 3 limbs with ldexp (96 bits > 53 bits of double) */
    double v = 0.0;
    int low_k = (top - 2 >= 0) ? (top - 2) : 0;
    for (int k = top; k >= low_k; --k) {
        v = ldexp(v, 32) + (double)x->w[k];
    }
    v = ldexp(v, 32 * (low_k - FRAC_LIMBS));
    /* Widen by 4 ULPs to cover all lower limbs and conversion rounding */
    double mag_lo = v, mag_hi = v;
    for (int u = 0; u < 4; ++u) {
        mag_lo = nextafter(mag_lo, 0.0);
        mag_hi = nextafter(mag_hi, INFINITY);
    }
    if (mag_lo < 0.0) mag_lo = 0.0;
    if (x->neg) {
        *lo_out = -mag_hi;
        *hi_out = -mag_lo;
    } else {
        *lo_out = mag_lo;
        *hi_out = mag_hi;
    }
}

/* =========================================================================
 * 2. Outward-Rounded IEEE-754 Double Interval Arithmetic (nextafter)
 * ========================================================================= */

typedef struct {
    double lo;
    double hi;
} Iv;

static double dn(double x) { return nextafter(x, -INFINITY); }
static double up(double x) { return nextafter(x, INFINITY); }

static Iv iv_exact(double x) { Iv r = {x, x}; return r; }
static Iv iv_add(Iv a, Iv b) { Iv r = {dn(a.lo + b.lo), up(a.hi + b.hi)}; return r; }
static Iv iv_sub(Iv a, Iv b) { Iv r = {dn(a.lo - b.hi), up(a.hi - b.lo)}; return r; }
static Iv iv_scale(double c, Iv a) {
    if (c >= 0.0) { Iv r = {dn(c * a.lo), up(c * a.hi)}; return r; }
    Iv r = {dn(c * a.hi), up(c * a.lo)};
    return r;
}
static Iv iv_mul(Iv a, Iv b) {
    double p0 = a.lo * b.lo, p1 = a.lo * b.hi, p2 = a.hi * b.lo, p3 = a.hi * b.hi;
    double mn = fmin(fmin(p0, p1), fmin(p2, p3));
    double mx = fmax(fmax(p0, p1), fmax(p2, p3));
    Iv r = {dn(mn), up(mx)};
    return r;
}
static Iv iv_div_pos(Iv a, Iv b) {
    /* Assumes b.lo > 0 */
    double p0 = a.lo / b.lo, p1 = a.lo / b.hi, p2 = a.hi / b.lo, p3 = a.hi / b.hi;
    double mn = fmin(fmin(p0, p1), fmin(p2, p3));
    double mx = fmax(fmax(p0, p1), fmax(p2, p3));
    Iv r = {dn(mn), up(mx)};
    return r;
}
static Iv iv_rat(int64_t num, int64_t den) {
    Iv a = iv_exact((double)num);
    Iv b = iv_exact((double)den);
    if (num == (int64_t)(double)num && den == (int64_t)(double)den) {
        return iv_div_pos(a, b);
    }
    /* Safe fallback for >53-bit ints */
    a.lo = dn((double)num); a.hi = up((double)num);
    b.lo = dn((double)den); b.hi = up((double)den);
    return iv_div_pos(a, b);
}
static Iv iv_exp_neg(Iv x) {
    /* exp(-x) is strictly decreasing: [exp(-x.hi), exp(-x.lo)] widened by 4 ULPs! */
    double lo = exp(-x.hi);
    double hi = exp(-x.lo);
    for (int i = 0; i < 4; ++i) { lo = dn(lo); hi = up(hi); }
    if (lo < 0.0) lo = 0.0;
    if (hi > 1.0 && x.lo >= 0.0) hi = 1.0;
    Iv r = {lo, hi};
    return r;
}
static Iv iv_sqrt(Iv x) {
    double lo = (x.lo <= 0.0) ? 0.0 : sqrt(x.lo);
    double hi = (x.hi <= 0.0) ? 0.0 : sqrt(x.hi);
    for (int i = 0; i < 4; ++i) {
        if (lo > 0.0) lo = dn(lo);
        if (hi > 0.0) hi = up(hi);
    }
    if (lo < 0.0) lo = 0.0;
    Iv r = {lo, hi};
    return r;
}

/* =========================================================================
 * 3. Exact 8x8 Z[i] Pauli Triangle Positivity Check (D^* = D, D^2 = 6D)
 * ========================================================================= */

typedef struct { int re, im; } ZI;
static ZI zi_add(ZI a, ZI b) { ZI r = {a.re + b.re, a.im + b.im}; return r; }
static ZI zi_mul(ZI a, ZI b) { ZI r = {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; return r; }

static bool verify_pauli_D2_eq_6D(bool corrupt_sign) {
    ZI I2[2][2] = {{{1,0},{0,0}}, {{0,0},{1,0}}};
    ZI X2[2][2] = {{{0,0},{1,0}}, {{1,0},{0,0}}};
    ZI Y2[2][2] = {{{0,0},{0,-1}}, {{0,1},{0,0}}};
    ZI Z2[2][2] = {{{1,0},{0,0}}, {{0,0},{-1,0}}};
    if (corrupt_sign) Y2[0][1].im = 1;

    ZI D[8][8];
    for (int i = 0; i < 8; ++i) {
        int i0 = i >> 2, i1 = (i >> 1) & 1, i2 = i & 1;
        for (int j = 0; j < 8; ++j) {
            int j0 = j >> 2, j1 = (j >> 1) & 1, j2 = j & 1;
            ZI s = {0, 0};
            /* 3 I */
            ZI t = zi_mul(zi_mul(I2[i0][j0], I2[i1][j1]), I2[i2][j2]);
            t.re *= 3; t.im *= 3;
            s = zi_add(s, t);
            /* T12 */
            s = zi_add(s, zi_mul(zi_mul(X2[i0][j0], X2[i1][j1]), I2[i2][j2]));
            s = zi_add(s, zi_mul(zi_mul(Y2[i0][j0], Y2[i1][j1]), I2[i2][j2]));
            s = zi_add(s, zi_mul(zi_mul(Z2[i0][j0], Z2[i1][j1]), I2[i2][j2]));
            /* T13 */
            s = zi_add(s, zi_mul(zi_mul(X2[i0][j0], I2[i1][j1]), X2[i2][j2]));
            s = zi_add(s, zi_mul(zi_mul(Y2[i0][j0], I2[i1][j1]), Y2[i2][j2]));
            s = zi_add(s, zi_mul(zi_mul(Z2[i0][j0], I2[i1][j1]), Z2[i2][j2]));
            /* T23 */
            s = zi_add(s, zi_mul(zi_mul(I2[i0][j0], X2[i1][j1]), X2[i2][j2]));
            s = zi_add(s, zi_mul(zi_mul(I2[i0][j0], Y2[i1][j1]), Y2[i2][j2]));
            s = zi_add(s, zi_mul(zi_mul(I2[i0][j0], Z2[i1][j1]), Z2[i2][j2]));
            D[i][j] = s;
        }
    }
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < 8; ++j)
            if (D[i][j].re != D[j][i].re || D[i][j].im != -D[j][i].im)
                return false;
    for (int i = 0; i < 8; ++i) {
        for (int j = 0; j < 8; ++j) {
            ZI acc = {0, 0};
            for (int k = 0; k < 8; ++k) acc = zi_add(acc, zi_mul(D[i][k], D[k][j]));
            if (acc.re != 6 * D[i][j].re || acc.im != 6 * D[i][j].im)
                return false;
        }
    }
    return true;
}

/* =========================================================================
 * 4. Exact 512-bit Machin Pi & Mehler-Hermite Projection Engine
 * ========================================================================= */

static FPIv fp_atan_inv(uint32_t m, int pairs) {
    FPIv term = fpiv_rat(1, m);
    FPIv s = fpiv_exact(fp_zero());
    uint32_t m2 = m * m;
    for (int k = 0; k < 2 * pairs; ++k) {
        FPIv t = fpiv_div_u32(term, (uint32_t)(2 * k + 1));
        if (k % 2 == 0) s = fpiv_add(s, t);
        else s = fpiv_sub(s, t);
        term = fpiv_div_u32(term, m2);
    }
    FPIv rem = fpiv_div_u32(term, (uint32_t)(4 * pairs + 1));
    FPIv r;
    r.lo = s.lo;
    r.hi = fp_add(&s.hi, &rem.hi);
    return r;
}

static FPIv fp_pi_bounds(void) {
    FPIv a5 = fp_atan_inv(5, 40);
    FPIv a239 = fp_atan_inv(239, 14);
    FPIv p1 = fpiv_mul_u32(a5, 16);
    FPIv p2 = fpiv_mul_u32(a239, 4);
    return fpiv_sub(p1, p2);
}

/* Compute exact 1 / pi via Newton or binary search? Simpler: we only need 2/pi!
 * Compute 2/pi directly: check 2/pi_hi <= q <= 2/pi_lo via binary search on FP! */
static FPIv fp_two_over_pi(FPIv pi_iv) {
    FP two = fp_from_u64(2);
    /* Binary search lo such that lo * pi_iv.hi <= 2, and hi such that hi * pi_iv.lo >= 2 */
    /* Start with 0.5 <= 2/pi <= 1.0 */
    FP lo = fp_zero();
    FP hi = fp_from_u64(1);
    /* Find max lo with lo * pi.hi <= 2: bit-by-bit from FRAC_LIMBS-1 down to 0! */
    for (int limb = FRAC_LIMBS - 1; limb >= 0; --limb) {
        for (int bit = 31; bit >= 0; --bit) {
            FP cand = lo;
            cand.w[limb] |= (1u << bit);
            FP pl, ph;
            fp_mul_mag_iv(&cand, &pi_iv.hi, &pl, &ph);
            if (fp_cmp(&ph, &two) <= 0) lo = cand;
        }
    }
    /* hi = lo + 2 ulps, verify hi * pi.lo >= 2 */
    hi = fp_add_ulp_mag(&lo);
    for (int k = 0; k < 4; ++k) {
        FP pl, ph;
        fp_mul_mag_iv(&hi, &pi_iv.lo, &pl, &ph);
        if (fp_cmp(&pl, &two) >= 0) break;
        hi = fp_add_ulp_mag(&hi);
    }
    FPIv r = {lo, hi};
    return r;
}

/* Exact Wallis integral int_0^{pi/2} sin^a t cos^b t dt (rational or rational * pi) */
static FPIv fp_wallis(int a, int b, FPIv pi_iv) {
    if (a % 2 == 0 && b % 2 == 0) {
        FPIv v = fpiv_exact(fp_from_u64(1));
        for (int k = 1; k < a; k += 2) v = fpiv_mul_u32(v, (uint32_t)k);
        for (int k = 1; k < b; k += 2) v = fpiv_mul_u32(v, (uint32_t)k);
        v = fpiv_mul(v, pi_iv);
        v = fpiv_div_u32(v, 2);
        for (int k = 2; k <= a + b; k += 2) v = fpiv_div_u32(v, (uint32_t)k);
        return v;
    }
    if (a % 2 == 1 && b % 2 == 1) {
        int p = (a - 1) / 2, q = (b - 1) / 2;
        FPIv v = fpiv_exact(fp_from_u64(1));
        for (int k = 2; k <= p; ++k) v = fpiv_mul_u32(v, (uint32_t)k);
        for (int k = 2; k <= q; ++k) v = fpiv_mul_u32(v, (uint32_t)k);
        v = fpiv_div_u32(v, 2);
        for (int k = 2; k <= p + q + 1; ++k) v = fpiv_div_u32(v, (uint32_t)k);
        return v;
    }
    FPIv v = fpiv_exact(fp_from_u64(1));
    for (int k = a - 1; k >= 1; k -= 2) v = fpiv_mul_u32(v, (uint32_t)k);
    for (int k = b - 1; k >= 1; k -= 2) v = fpiv_mul_u32(v, (uint32_t)k);
    for (int k = a + b; k >= 2; k -= 2) v = fpiv_div_u32(v, (uint32_t)k);
    return v;
}

#define MAX_K 44
#define MAX_RW 96

typedef struct {
    int kn, kd;
    Iv c0[MAX_K + 1];
    Iv cth[MAX_K + 1];
    Iv cph[MAX_K + 1];
} MehlerData;

static void compute_mehler_c99(int kn, int kd, int k_max, int r_wallis, FPIv pi_iv, FPIv two_over_pi, MehlerData *out) {
    out->kn = kn;
    out->kd = kd;
    FPIv kappa = fpiv_rat(kn, (uint32_t)kd);
    FPIv one = fpiv_exact(fp_from_u64(1));
    /* eta2 = 1 - kappa^2 = (kd^2 - kn^2) / kd^2 */
    int64_t eta_num = (int64_t)kd * kd - (int64_t)kn * kn;
    uint32_t eta_den = (uint32_t)((int64_t)kd * kd);
    int r_count = (eta_num == 0) ? 1 : r_wallis;

    FPIv w_bin[MAX_RW + 1];
    w_bin[0] = one;
    for (int r = 1; r <= r_wallis; ++r) {
        /* w_bin[r] = w_bin[r-1] * (2r - 1) / (2r) * eta2 */
        FPIv t = fpiv_mul_u32(w_bin[r - 1], (uint32_t)(2 * r - 1));
        t = fpiv_div_u32(t, (uint32_t)(2 * r));
        t = fpiv_mul_u32(t, (uint32_t)eta_num);
        t = fpiv_div_u32(t, eta_den);
        w_bin[r] = t;
    }
    FPIv tail_factor = fpiv_exact(fp_zero());
    if (eta_num > 0) {
        /* w_bin[r_wallis] / (1 - eta2) = w_bin[r_wallis] * kd^2 / kn^2 */
        tail_factor = fpiv_mul_u32(w_bin[r_wallis], (uint32_t)((int64_t)kd * kd));
        tail_factor = fpiv_div_u32(tail_factor, (uint32_t)((int64_t)kn * kn));
    }

    /* Cache angular integrals get_ang(a, b) for 0 <= a <= k_max + 3, 0 <= b <= k_max + 2 */
    static FPIv ang_cache[MAX_K + 6][MAX_K + 6];
    static bool ang_valid[MAX_K + 6][MAX_K + 6];
    memset(ang_valid, 0, sizeof(ang_valid));

    /* Precompute Hermite He_n(z) coefficients as exact scaled values: He_n(z) = sum h[n][d] z^d */
    /* Actually we compute directly inside project_sq using recurrence or exact ratios! */
    /* Even cleaner: precompute exact FPIv tables for He_n[d] and L_p^(alpha)[j] / 2^j! */
    static FPIv he_c[MAX_K + 1][MAX_K + 1];
    static bool he_nz[MAX_K + 1][MAX_K + 1];
    memset(he_nz, 0, sizeof(he_nz));
    for (int n = 0; n <= k_max; ++n) {
        /* k=0: coeff = 1 at deg n; step k -> k+1: coeff *= - (n-2k)(n-2k-1) / (2*(k+1)) */
        FPIv cur = one;
        he_c[n][n] = cur;
        he_nz[n][n] = true;
        for (int k = 0; 2 * (k + 1) <= n; ++k) {
            int deg = n - 2 * (k + 1);
            cur = fpiv_mul_u32(cur, (uint32_t)((n - 2 * k) * (n - 2 * k - 1)));
            cur = fpiv_div_u32(cur, (uint32_t)(2 * (k + 1)));
            cur = fpiv_neg(cur);
            he_c[n][deg] = cur;
            he_nz[n][deg] = true;
        }
    }

    static FPIv lag_c[2][MAX_K / 2 + 2][MAX_K / 2 + 2];
    for (int alpha = 0; alpha <= 1; ++alpha) {
        for (int p = 0; p <= k_max / 2; ++p) {
            /* j=0: comb(p+alpha, p); step j -> j+1: coeff *= -(p - j) / (2 * (j+1) * (alpha + j + 1)) */
            FPIv cur = fpiv_exact(fp_from_u64((uint64_t)(alpha == 0 ? 1 : p + 1)));
            lag_c[alpha][p][0] = cur;
            for (int j = 0; j < p; ++j) {
                cur = fpiv_mul_u32(cur, (uint32_t)(p - j));
                cur = fpiv_div_u32(cur, (uint32_t)(2 * (j + 1) * (alpha + j + 1)));
                cur = fpiv_neg(cur);
                lag_c[alpha][p][j + 1] = cur;
            }
        }
    }

    /* Radial moment factor rad_c[d] */
    FPIv rad_c[MAX_K + 4];
    for (int d = 0; d <= k_max + 2; ++d) {
        FPIv v = one;
        if (d % 2 == 0) {
            for (int k = 1; k <= d + 1; k += 2) v = fpiv_mul_u32(v, (uint32_t)k);
        } else {
            int m = (d + 1) / 2;
            for (int k = 1; k <= m; ++k) v = fpiv_mul_u32(v, (uint32_t)(2 * k));
        }
        rad_c[d] = v;
    }

    FPIv c0_fp[MAX_K + 1], cth_fp[MAX_K + 1];
    for (int k = 0; k <= k_max; ++k) {
        c0_fp[k] = fpiv_exact(fp_zero());
        cth_fp[k] = fpiv_exact(fp_zero());
    }

    /* Helper macro-like loop for project_sq */
    for (int k = 0; k <= k_max; ++k) {
        for (int mode = 0; mode < 2; ++mode) {
            if (mode == 1 && k < 1) continue;
            int pmax = (mode == 0) ? (k / 2) : ((k - 1) / 2);
            for (int p = 0; p <= pmax; ++p) {
                int nz = k - 2 * p - mode;
                int is_c0 = (mode == 0) ? (nz % 2 == 1) : (nz % 2 == 0);
                int sin_p, cos_p;
                FPIv cf;
                if (mode == 0 && is_c0) { sin_p = 0; cos_p = 1; cf = kappa; }
                else if (mode == 0 && !is_c0) { sin_p = 1; cos_p = 0; cf = fpiv_neg(one); }
                else if (mode == 1 && is_c0) { sin_p = 1; cos_p = 0; cf = one; }
                else { sin_p = 0; cos_p = 1; cf = kappa; }

                FPIv tot = fpiv_exact(fp_zero());
                for (int j = 0; j <= p; ++j) {
                    FPIv cl = lag_c[mode][p][j];
                    for (int dz = nz % 2; dz <= nz; dz += 2) {
                        if (!he_nz[nz][dz]) continue;
                        int aa = 2 * j + mode + sin_p + 1;
                        int bb = dz + cos_p;
                        if (!ang_valid[aa][bb]) {
                            FPIv acc = fpiv_exact(fp_zero());
                            for (int r = 0; r < r_count; ++r) {
                                FPIv wv = fp_wallis(aa, bb + 2 * r, pi_iv);
                                acc = fpiv_add(acc, fpiv_mul(w_bin[r], wv));
                            }
                            if (eta_num > 0) {
                                FPIv tw = fp_wallis(aa, bb + 2 * r_wallis, pi_iv);
                                FPIv tb = fpiv_mul(tail_factor, tw);
                                acc.hi = fp_add(&acc.hi, &tb.hi);
                            }
                            ang_cache[aa][bb] = acc;
                            ang_valid[aa][bb] = true;
                        }
                        FPIv term = fpiv_mul(cf, cl);
                        term = fpiv_mul(term, he_c[nz][dz]);
                        term = fpiv_mul(term, rad_c[2 * j + mode + dz]);
                        term = fpiv_mul(term, ang_cache[aa][bb]);
                        tot = fpiv_add(tot, term);
                    }
                }
                FPIv sq = fpiv_sq(tot);
                for (int f = 2; f <= nz; ++f) sq = fpiv_div_u32(sq, (uint32_t)f);
                if (mode == 1) sq = fpiv_div_u32(sq, (uint32_t)(2 * (p + 1)));
                if (k % 2 == 1) sq = fpiv_mul(sq, two_over_pi);
                if (is_c0) c0_fp[k] = fpiv_add(c0_fp[k], sq);
                else cth_fp[k] = fpiv_add(cth_fp[k], sq);
            }
        }
    }

    /* Convert c0, cth, cph to outward-rounded double intervals */
    for (int k = 0; k <= k_max; ++k) {
        double l1, h1, l2, h2;
        fp_to_double_bounds(&c0_fp[k].lo, &l1, &h1);
        fp_to_double_bounds(&c0_fp[k].hi, &l2, &h2);
        out->c0[k].lo = l1; out->c0[k].hi = h2;

        fp_to_double_bounds(&cth_fp[k].lo, &l1, &h1);
        fp_to_double_bounds(&cth_fp[k].hi, &l2, &h2);
        out->cth[k].lo = l1; out->cth[k].hi = h2;

        out->cph[k].lo = 0.0; out->cph[k].hi = 0.0;
    }

    /* Exact cph[2m+1] = ((1/2)_m)^2 / (4 * m! * (m+1)!) * pi */
    FPIv cph_cur = fpiv_div_u32(pi_iv, 4);
    for (int m = 0; 2 * m + 1 <= k_max; ++m) {
        if (m > 0) {
            cph_cur = fpiv_mul_u32(cph_cur, (uint32_t)((2 * m - 1) * (2 * m - 1)));
            cph_cur = fpiv_div_u32(cph_cur, (uint32_t)(4 * m * (m + 1)));
        }
        double l1, h1, l2, h2;
        fp_to_double_bounds(&cph_cur.lo, &l1, &h1);
        fp_to_double_bounds(&cph_cur.hi, &l2, &h2);
        out->cph[2 * m + 1].lo = l1;
        out->cph[2 * m + 1].hi = h2;
    }
}

static Iv eval_series_c99(const Iv *c, int k_max, double x_lo, double x_hi, bool is_even) {
    double sum_lo_c = 0.0;
    double f_lo = 0.0, f_hi = 0.0;
    int start = is_even ? 0 : 1;
    Iv px = is_even ? iv_exact(1.0) : (Iv){x_lo, x_hi};
    Iv x2 = iv_mul((Iv){x_lo, x_hi}, (Iv){x_lo, x_hi});
    for (int k = start; k <= k_max; k += 2) {
        sum_lo_c = dn(sum_lo_c + c[k].lo);
        Iv term = iv_mul(c[k], px);
        f_lo = dn(f_lo + term.lo);
        f_hi = up(f_hi + term.hi);
        px = iv_mul(px, x2);
    }
    double rem = up(1.0 - sum_lo_c);
    if (rem > 0.0) {
        f_hi = up(f_hi + up(rem * px.hi));
    }
    if (f_lo < 0.0) f_lo = 0.0;
    return (Iv){f_lo, f_hi};
}

/* =========================================================================
 * 5. Minimal Self-Contained JSON Parser for C_50a Certificate
 * ========================================================================= */

#define MAX_COMPS 128
#define MAX_KAPPAS 8

typedef struct {
    int kind; /* 0 = exp_unif, 1 = auto_singlet */
    int kn, kd;
    int64_t pa, pb, pc;
    int ln, ld;
    int64_t an, ad, bn, bd;
    int64_t w_num;
    int mh_idx;
} Comp;

typedef struct {
    int64_t lb_n, lb_d;
    int64_t pa, pb, pc;
    int64_t w_den;
    int k_max, r_wallis;
    int n_comps;
    Comp comps[MAX_COMPS];
} Cert;

static void skip_ws(const char **p) {
    while (**p && (isspace((unsigned char)**p) || **p == ',' || **p == ':')) (*p)++;
}

static bool parse_int64(const char **p, int64_t *out) {
    skip_ws(p);
    char *end = NULL;
    long long v = strtoll(*p, &end, 10);
    if (end == *p) return false;
    *out = (int64_t)v;
    *p = end;
    return true;
}

static bool parse_rat_pair(const char **p, int64_t *n, int64_t *d) {
    skip_ws(p);
    if (**p != '[') return false;
    (*p)++;
    if (!parse_int64(p, n)) return false;
    if (!parse_int64(p, d)) return false;
    skip_ws(p);
    if (**p != ']') return false;
    (*p)++;
    return true;
}

static bool parse_string(const char **p, char *buf, size_t cap) {
    skip_ws(p);
    if (**p != '"') return false;
    (*p)++;
    size_t i = 0;
    while (**p && **p != '"') {
        if (i + 1 < cap) buf[i++] = **p;
        (*p)++;
    }
    if (**p != '"') return false;
    (*p)++;
    buf[i] = '\0';
    return true;
}

static bool parse_cert_file(const char *path, Cert *cert) {
    FILE *f = fopen(path, "rb");
    if (!f) return false;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(f); return false; }
    size_t nr = fread(buf, 1, (size_t)sz, f);
    buf[nr] = '\0';
    fclose(f);

    memset(cert, 0, sizeof(*cert));
    const char *p = buf;
    skip_ws(&p);
    if (*p != '{') { free(buf); return false; }
    p++;
    char key[64], val[64];
    while (*p && *p != '}') {
        skip_ws(&p);
        if (*p == '}') break;
        if (!parse_string(&p, key, sizeof(key))) { free(buf); return false; }
        skip_ws(&p);
        if (strcmp(key, "claimed_lb") == 0) {
            if (!parse_rat_pair(&p, &cert->lb_n, &cert->lb_d)) { free(buf); return false; }
        } else if (strcmp(key, "pythagorean_frame") == 0) {
            if (*p != '[') { free(buf); return false; }
            p++;
            if (!parse_int64(&p, &cert->pa) || !parse_int64(&p, &cert->pb) || !parse_int64(&p, &cert->pc)) { free(buf); return false; }
            skip_ws(&p);
            if (*p != ']') { free(buf); return false; }
            p++;
        } else if (strcmp(key, "weight_den") == 0) {
            if (!parse_int64(&p, &cert->w_den)) { free(buf); return false; }
        } else if (strcmp(key, "k_max") == 0) {
            int64_t v; if (!parse_int64(&p, &v)) { free(buf); return false; } cert->k_max = (int)v;
        } else if (strcmp(key, "r_wallis") == 0) {
            int64_t v; if (!parse_int64(&p, &v)) { free(buf); return false; } cert->r_wallis = (int)v;
        } else if (strcmp(key, "components") == 0) {
            if (*p != '[') { free(buf); return false; }
            p++;
            while (*p && *p != ']') {
                skip_ws(&p);
                if (*p == ']') break;
                if (*p != '{' || cert->n_comps >= MAX_COMPS) { free(buf); return false; }
                p++;
                Comp *c = &cert->comps[cert->n_comps++];
                memset(c, 0, sizeof(*c));
                while (*p && *p != '}') {
                    skip_ws(&p);
                    if (*p == '}') break;
                    if (!parse_string(&p, key, sizeof(key))) { free(buf); return false; }
                    skip_ws(&p);
                    if (strcmp(key, "kind") == 0) {
                        if (!parse_string(&p, val, sizeof(val))) { free(buf); return false; }
                        if (strcmp(val, "exp_unif") == 0) c->kind = 0;
                        else if (strcmp(val, "auto_singlet") == 0) c->kind = 1;
                        else { free(buf); return false; }
                    } else if (strcmp(key, "kappa") == 0) {
                        int64_t n, d; if (!parse_rat_pair(&p, &n, &d)) { free(buf); return false; }
                        c->kn = (int)n; c->kd = (int)d;
                    } else if (strcmp(key, "frame") == 0) {
                        if (*p != '[') { free(buf); return false; }
                        p++;
                        if (!parse_int64(&p, &c->pa) || !parse_int64(&p, &c->pb) || !parse_int64(&p, &c->pc)) { free(buf); return false; }
                        skip_ws(&p);
                        if (*p != ']') { free(buf); return false; }
                        p++;
                    } else if (strcmp(key, "lam") == 0) {
                        int64_t n, d; if (!parse_rat_pair(&p, &n, &d)) { free(buf); return false; }
                        c->ln = (int)n; c->ld = (int)d;
                    } else if (strcmp(key, "a") == 0) {
                        if (!parse_rat_pair(&p, &c->an, &c->ad)) { free(buf); return false; }
                    } else if (strcmp(key, "b") == 0) {
                        if (!parse_rat_pair(&p, &c->bn, &c->bd)) { free(buf); return false; }
                    } else if (strcmp(key, "weight_num") == 0) {
                        if (!parse_int64(&p, &c->w_num)) { free(buf); return false; }
                    } else { free(buf); return false; }
                }
                if (*p != '}') { free(buf); return false; }
                p++;
            }
            if (*p != ']') { free(buf); return false; }
            p++;
        } else {
            /* skip string value */
            if (!parse_string(&p, val, sizeof(val))) { free(buf); return false; }
        }
    }
    free(buf);
    return true;
}

/* =========================================================================
 * 6. Complete Certificate Verification & 8/8 Negative Controls
 * ========================================================================= */

static Iv unif_cdf_iv(Iv t, Iv a, Iv b) {
    if (t.hi <= a.lo) return iv_exact(0.0);
    if (t.lo >= b.hi) return iv_exact(1.0);
    Iv num = iv_sub(t, a);
    Iv den = iv_sub(b, a);
    Iv r = iv_div_pos(num, den);
    if (r.lo < 0.0) r.lo = 0.0;
    if (r.hi > 1.0) r.hi = 1.0;
    return r;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x < y) ? -1 : (x > y) ? 1 : 0;
}

typedef struct {
    double lo, hi;
    int depth;
} Seg;

static bool verify_cert(const Cert *cert, bool corrupt_pauli, int *total_leaves_out, double *min_margin_out) {
    if (!verify_pauli_D2_eq_6D(corrupt_pauli)) return false;
    if (cert->lb_n <= 0 || cert->lb_d <= 0 || cert->lb_n >= cert->lb_d) return false;
    if (cert->pc != 0) {
        if (cert->pa <= 0 || cert->pb <= 0 || cert->pc <= 0) return false;
        if (cert->pa * cert->pa + cert->pb * cert->pb != cert->pc * cert->pc) return false;
    }
    if (cert->w_den <= 0 || cert->n_comps <= 0) return false;
    if (cert->k_max < 12 || cert->k_max > MAX_K || cert->r_wallis < 24 || cert->r_wallis > MAX_RW) return false;

    int64_t w_sum = 0;
    int n_mh = 0;
    MehlerData mh[MAX_KAPPAS];
    int mh_map[MAX_COMPS];
    int64_t c_pa[MAX_COMPS], c_pb[MAX_COMPS], c_pc[MAX_COMPS];

    for (int i = 0; i < cert->n_comps; ++i) {
        const Comp *c = &cert->comps[i];
        if (c->w_num <= 0) return false;
        w_sum += c->w_num;
        if (c->kind == 0) {
            if (c->kn <= 0 || c->kd <= 0 || c->kn > c->kd) return false;
            int64_t pa = (c->pc != 0) ? c->pa : cert->pa;
            int64_t pb = (c->pc != 0) ? c->pb : cert->pb;
            int64_t pc = (c->pc != 0) ? c->pc : cert->pc;
            if (pa <= 0 || pb <= 0 || pc <= 0 || pa * pa + pb * pb != pc * pc) return false;
            c_pa[i] = pa; c_pb[i] = pb; c_pc[i] = pc;
            if (c->ln <= 0 || c->ld <= 0 || 2 * c->ln > c->ld) return false;
            if (c->an <= 0 || c->ad <= 0 || c->bn <= 0 || c->bd <= 0) return false;
            if (c->an * c->bd >= c->bn * c->ad) return false;
            if (2 * c->bn > c->bd) return false;
            int found = -1;
            for (int j = 0; j < n_mh; ++j)
                if (mh[j].kn * c->kd == c->kn * mh[j].kd) { found = j; break; }
            if (found < 0) {
                if (n_mh >= MAX_KAPPAS) return false;
                mh[n_mh].kn = c->kn;
                mh[n_mh].kd = c->kd;
                found = n_mh++;
            }
            mh_map[i] = found;
        } else if (c->kind == 1) {
            c_pa[i] = c_pb[i] = c_pc[i] = 0;
            mh_map[i] = -1;
        } else {
            return false;
        }
    }
    if (w_sum != cert->w_den) return false;

    /* Compute exact 512-bit Mehler-Hermite tables for each unique kappa */
    FPIv pi_iv = fp_pi_bounds();
    FPIv two_over_pi = fp_two_over_pi(pi_iv);
    for (int j = 0; j < n_mh; ++j) {
        compute_mehler_c99(mh[j].kn, mh[j].kd, cert->k_max, cert->r_wallis, pi_iv, two_over_pi, &mh[j]);
    }

    Iv lb_iv = iv_rat(cert->lb_n, cert->lb_d);
    Iv w_iv[MAX_COMPS], lam_iv[MAX_COMPS], a_iv[MAX_COMPS], b_iv[MAX_COMPS], e2lam_iv[MAX_COMPS];
    Iv s2phi_iv[MAX_COMPS], sp2_iv[MAX_COMPS], cp2_iv[MAX_COMPS];
    for (int i = 0; i < cert->n_comps; ++i) {
        w_iv[i] = iv_rat(cert->comps[i].w_num, cert->w_den);
        if (cert->comps[i].kind == 0) {
            lam_iv[i] = iv_rat(cert->comps[i].ln, cert->comps[i].ld);
            a_iv[i]   = iv_rat(cert->comps[i].an, cert->comps[i].ad);
            b_iv[i]   = iv_rat(cert->comps[i].bn, cert->comps[i].bd);
            e2lam_iv[i] = iv_exp_neg(iv_scale(2.0, lam_iv[i]));
            s2phi_iv[i] = iv_rat(2 * c_pa[i] * c_pb[i], c_pc[i] * c_pc[i]);
            sp2_iv[i]   = iv_rat(c_pa[i] * c_pa[i], c_pc[i] * c_pc[i]);
            cp2_iv[i]   = iv_rat(c_pb[i] * c_pb[i], c_pc[i] * c_pc[i]);
        }
    }

    /* Exact region boundary points */
    double s_m23_lo = dn(-2.0 / 3.0);
    double s_m13_lo = dn(-1.0 / 3.0), s_m13_hi = up(-1.0 / 3.0);
    double s_p13_hi = up(1.0 / 3.0);

    /* Helper: evaluate lower bound on [sum w_m E_m(s) - claimed_lb*(1-3s)/2] on [slo, shi] */
    /* Region 0 = R1a (auto_singlet active, s < -2/3), 1 = R1b (s in [-2/3, -1/3]),
     * 2 = R2 (s in [-1/3, 0]), 3 = R3 (s in [0, 1/3]). */
    double min_margin = 1e9;
    int leaves = 0;

    /* Exact point check covering [-2/3_lo, -2/3_hi] with auto_singlet = 1/2 */
    double reg_bounds[4][2] = {
        {-1.0, s_m23_lo},
        {s_m23_lo, s_m13_hi},
        {s_m13_lo, 0.0},
        {0.0, s_p13_hi}
    };

    /* Collect breakpoint split hints */
    double hints[MAX_COMPS * 6 + 16];
    int n_hints = 0;
    for (int i = 0; i < cert->n_comps; ++i) {
        if (cert->comps[i].kind == 0) {
            double ts[2] = {(double)cert->comps[i].an / cert->comps[i].ad, (double)cert->comps[i].bn / cert->comps[i].bd};
            for (int q = 0; q < 2; ++q) {
                double pts[3] = {-(1.0 + 2.0 * ts[q]) / 3.0, -(1.0 + 2.0 * (1.0 - ts[q])) / 3.0, (4.0 * ts[q] - 1.0) / 3.0};
                for (int r = 0; r < 3; ++r)
                    if (pts[r] > -1.0 && pts[r] < 1.0 / 3.0) hints[n_hints++] = pts[r];
            }
        }
    }
    qsort(hints, (size_t)n_hints, sizeof(double), cmp_double);

    Seg *stack = (Seg *)malloc(65536 * sizeof(Seg));
    if (!stack) return false;

    for (int reg = 0; reg < 4; ++reg) {
        double rlo = reg_bounds[reg][0];
        double rhi = reg_bounds[reg][1];
        /* Build initial segments from hints inside (rlo, rhi) */
        double segs[MAX_COMPS * 6 + 32];
        int ns = 0;
        segs[ns++] = rlo;
        for (int i = 0; i < n_hints; ++i)
            if (hints[i] > rlo + 1e-12 && hints[i] < rhi - 1e-12)
                if (hints[i] > segs[ns - 1] + 1e-12) segs[ns++] = hints[i];
        segs[ns++] = rhi;

        int sp = 0;
        for (int i = ns - 2; i >= 0; --i) {
            stack[sp++] = (Seg){segs[i], segs[i + 1], 0};
        }

        while (sp > 0) {
            Seg sg = stack[--sp];
            double slo = sg.lo, shi = sg.hi;
            double eng_lo = 0.0;
            /* Conservative upper bound on SDP(s) = (1 - 3*s)/2 on [slo, shi] */
            double sdp_hi = up(up(1.0 - dn(3.0 * slo)) * 0.5);

            if (reg == 0 || reg == 1) {
                double x_lo = fmax(0.0, dn(-shi));
                Iv z_lo_iv = iv_scale(0.5, iv_sub(iv_exact(-1.0), iv_scale(3.0, iv_exact(shi))));
                if (z_lo_iv.lo < 0.0) z_lo_iv.lo = 0.0;
                if (z_lo_iv.hi < 0.0) z_lo_iv.hi = 0.0;
                Iv omz_hi_iv = iv_sub(iv_exact(1.0), (Iv){z_lo_iv.lo, z_lo_iv.lo});

                Iv f0_v[MAX_KAPPAS], fsum_v[MAX_KAPPAS];
                for (int j = 0; j < n_mh; ++j) {
                    f0_v[j] = eval_series_c99(mh[j].c0, cert->k_max, x_lo, x_lo, false);
                    Iv fth = eval_series_c99(mh[j].cth, cert->k_max, x_lo, x_lo, true);
                    Iv fph = eval_series_c99(mh[j].cph, cert->k_max, x_lo, x_lo, false);
                    fsum_v[j] = iv_add(fth, fph);
                }

                for (int i = 0; i < cert->n_comps; ++i) {
                    int mj = mh_map[i];
                    if (cert->comps[i].kind == 1) {
                        double ev = (reg == 0) ? 2.0 : 0.5;
                        eng_lo = dn(eng_lo + dn(w_iv[i].lo * ev));
                    } else {
                        Iv e1 = iv_exp_neg(iv_mul(lam_iv[i], omz_hi_iv));
                        Iv e2 = iv_mul(e1, e1);
                        Iv e2z = iv_exp_neg(iv_mul(iv_scale(2.0, lam_iv[i]), z_lo_iv));
                        Iv rad = iv_sub(iv_exact(1.0), e2z);
                        Iv sth = iv_sqrt(rad);
                        Iv pact = unif_cdf_iv((Iv){z_lo_iv.lo, z_lo_iv.lo}, a_iv[i], b_iv[i]);
                        Iv plt  = unif_cdf_iv((Iv){omz_hi_iv.hi, omz_hi_iv.hi}, a_iv[i], b_iv[i]);
                        double p_free_lo = fmax(0.0, dn(1.0 - plt.hi));
                        double p_both_lo = fmax(0.0, dn(pact.lo - plt.hi));
                        double p_act_only_lo = fmax(0.0, dn(pact.lo - p_both_lo));
                        double ec2_lo = dn(p_free_lo + dn(dn(1.0 - p_free_lo) * e2.lo));
                        /* Note: p_free_lo <= true p_free and e2 <= 1, so p_free + (1-p_free)*e2 = e2 + p_free*(1-e2) >= e2.lo + p_free_lo*(1-e2.lo)! */
                        double ec2_safe = dn(e2.lo + dn(p_free_lo * fmax(0.0, dn(1.0 - e2.lo))));
                        if (ec2_safe < ec2_lo) ec2_lo = ec2_safe;
                        double eac_lo = dn(p_both_lo + dn(p_act_only_lo * e1.lo));
                        double yx_lo = dn(dn(dn(eac_lo * sth.lo) * s2phi_iv[i].lo) * fsum_v[mj].lo);
                        double em_lo = dn(0.5 * dn(1.0 + dn(ec2_lo * f0_v[mj].lo) + yx_lo));
                        eng_lo = dn(eng_lo + dn(w_iv[i].lo * em_lo));
                    }
                }
            } else if (reg == 2) {
                double x_lo = fmax(0.0, dn(-shi));
                double x_hi = fmin(1.0, up(-slo));
                Iv yy_arg = iv_scale(0.25, iv_add(iv_exact(1.0), iv_scale(3.0, iv_exact(shi))));

                double f0_lo_v[MAX_KAPPAS], fth_hi_v[MAX_KAPPAS], fph_lo_v[MAX_KAPPAS];
                for (int j = 0; j < n_mh; ++j) {
                    Iv f0 = eval_series_c99(mh[j].c0, cert->k_max, x_lo, x_lo, false);
                    Iv fth = eval_series_c99(mh[j].cth, cert->k_max, x_hi, x_hi, true);
                    Iv fph = eval_series_c99(mh[j].cph, cert->k_max, x_lo, x_lo, false);
                    f0_lo_v[j] = f0.lo;
                    fth_hi_v[j] = fth.hi;
                    fph_lo_v[j] = fph.lo;
                }

                for (int i = 0; i < cert->n_comps; ++i) {
                    int mj = mh_map[i];
                    if (cert->comps[i].kind == 1) {
                        eng_lo = dn(eng_lo + dn(w_iv[i].lo * 0.5));
                    } else {
                        double nyy_lo = dn(dn(cp2_iv[i].lo * fph_lo_v[mj]) - up(sp2_iv[i].hi * fth_hi_v[mj]));
                        double yy_lo = 0.0;
                        if (nyy_lo < 0.0) {
                            Iv py = unif_cdf_iv((Iv){yy_arg.hi, yy_arg.hi}, a_iv[i], b_iv[i]);
                            double om_e2_hi = up(1.0 - e2lam_iv[i].lo);
                            yy_lo = dn(dn(py.hi * om_e2_hi) * nyy_lo);
                        }
                        double em_lo = dn(0.5 * dn(1.0 + dn(e2lam_iv[i].lo * f0_lo_v[mj]) + yy_lo));
                        eng_lo = dn(eng_lo + dn(w_iv[i].lo * em_lo));
                    }
                }
            } else {
                double x_hi = fmin(1.0, up(shi));
                Iv yy_arg = iv_scale(0.25, iv_add(iv_exact(1.0), iv_scale(3.0, iv_exact(shi))));

                double f0_hi_v[MAX_KAPPAS], fth_hi_v[MAX_KAPPAS], fph_hi_v[MAX_KAPPAS];
                for (int j = 0; j < n_mh; ++j) {
                    Iv f0 = eval_series_c99(mh[j].c0, cert->k_max, x_hi, x_hi, false);
                    Iv fth = eval_series_c99(mh[j].cth, cert->k_max, x_hi, x_hi, true);
                    Iv fph = eval_series_c99(mh[j].cph, cert->k_max, x_hi, x_hi, false);
                    f0_hi_v[j] = f0.hi;
                    fth_hi_v[j] = fth.hi;
                    fph_hi_v[j] = fph.hi;
                }

                for (int i = 0; i < cert->n_comps; ++i) {
                    int mj = mh_map[i];
                    if (cert->comps[i].kind == 1) {
                        /* Maximally mixed unmatched vertices => exact energy 1/2 everywhere outside M */
                        eng_lo = dn(eng_lo + dn(w_iv[i].lo * 0.5));
                    } else {
                        double nyy_lo = dn(-up(sp2_iv[i].hi * fth_hi_v[mj]) - up(cp2_iv[i].hi * fph_hi_v[mj]));
                        Iv py = unif_cdf_iv((Iv){yy_arg.hi, yy_arg.hi}, a_iv[i], b_iv[i]);
                        double om_e2_hi = up(1.0 - e2lam_iv[i].lo);
                        double yy_lo = dn(dn(py.hi * om_e2_hi) * nyy_lo);
                        double em_lo = dn(0.5 * dn(dn(1.0 - f0_hi_v[mj]) + yy_lo));
                        eng_lo = dn(eng_lo + dn(w_iv[i].lo * em_lo));
                    }
                }
            }

            double margin = dn(eng_lo - up(lb_iv.hi * sdp_hi));
            if (margin > 0.0) {
                leaves++;
                if (margin < min_margin) min_margin = margin;
            } else {
                if (sg.depth >= 24 || sp + 2 >= 65536) {
                    free(stack);
                    return false;
                }
                double mid = 0.5 * (slo + shi);
                if (mid <= slo || mid >= shi) {
                    free(stack);
                    return false;
                }
                stack[sp++] = (Seg){mid, shi, sg.depth + 1};
                stack[sp++] = (Seg){slo, mid, sg.depth + 1};
            }
        }
    }

    free(stack);
    if (total_leaves_out) *total_leaves_out = leaves;
    if (min_margin_out) *min_margin_out = min_margin;
    return true;
}

int main(int argc, char **argv) {
    const char *cert_path = NULL;
    bool run_nc = false;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--cert") == 0 && i + 1 < argc) cert_path = argv[++i];
        else if (strcmp(argv[i], "--neg-controls") == 0) run_nc = true;
    }
    if (!cert_path) {
        fprintf(stderr, "Usage: %s --cert <cert.json> [--neg-controls]\n", argv[0]);
        return 2;
    }

    Cert cert;
    if (!parse_cert_file(cert_path, &cert)) {
        fprintf(stderr, "[ERROR] Failed to parse certificate %s\n", cert_path);
        return 1;
    }

    int leaves = 0;
    double min_margin = 0.0;
    if (!verify_cert(&cert, false, &leaves, &min_margin)) {
        fprintf(stderr, "[FAIL] Certificate failed C99 verification!\n");
        return 1;
    }
    printf("[C99 PASS] C_50a >= %lld/%lld (%.7f)\n",
           (long long)cert.lb_n, (long long)cert.lb_d, (double)cert.lb_n / (double)cert.lb_d);
    printf("  Exact 8x8 Z[i] D^2 = 6D: PASS\n");
    printf("  Exact 768-bit (320 frac bits) fixed-point Mehler-Hermite + outward IEEE-754 leaves: %d\n", leaves);
    printf("  Minimum certified margin: +%.3e\n", min_margin);

    if (run_nc) {
        int rej = 0;
        const int tot = 8;
        int exp_i = -1;
        for (int i = 0; i < cert.n_comps; ++i) if (cert.comps[i].kind == 0) { exp_i = i; break; }

        Cert bad;
        /* NC1 */ bad = cert; bad.comps[0].w_num += 1;
        if (!verify_cert(&bad, false, NULL, NULL)) { rej++; printf("  [NC PASS] NC1_weight_sum: REJECTED\n"); }
        /* NC2 */ bad = cert; bad.comps[0].w_num = -1;
        if (!verify_cert(&bad, false, NULL, NULL)) { rej++; printf("  [NC PASS] NC2_negative_weight: REJECTED\n"); }
        /* NC3 */ bad = cert; if (bad.comps[exp_i].pc != 0) bad.comps[exp_i].pc += 1; else bad.pc += 1;
        if (!verify_cert(&bad, false, NULL, NULL)) { rej++; printf("  [NC PASS] NC3_pythagorean_fail: REJECTED\n"); }
        /* NC4 */ bad = cert; bad.comps[exp_i].an = bad.comps[exp_i].bn; bad.comps[exp_i].ad = bad.comps[exp_i].bd;
        if (!verify_cert(&bad, false, NULL, NULL)) { rej++; printf("  [NC PASS] NC4_degenerate_bin: REJECTED\n"); }
        /* NC5 */ bad = cert; bad.comps[exp_i].bn = 3; bad.comps[exp_i].bd = 5;
        if (!verify_cert(&bad, false, NULL, NULL)) { rej++; printf("  [NC PASS] NC5_bin_gt_half: REJECTED\n"); }
        /* NC6 */ bad = cert;
        if (!verify_cert(&bad, true, NULL, NULL)) { rej++; printf("  [NC PASS] NC6_corrupt_pauli_D2_6D: REJECTED\n"); }
        /* NC7 */ bad = cert; bad.lb_n = 626; bad.lb_d = 1000;
        if (!verify_cert(&bad, false, NULL, NULL)) { rej++; printf("  [NC PASS] NC7_overtight_target_0.626: REJECTED\n"); }
        /* NC8 */ bad = cert; bad.comps[exp_i].kn = 11; bad.comps[exp_i].kd = 10;
        if (!verify_cert(&bad, false, NULL, NULL)) { rej++; printf("  [NC PASS] NC8_kappa_gt_1: REJECTED\n"); }

        printf("[C99 NEG CONTROLS] %d/%d REJECTED.\n", rej, tot);
        if (rej != tot) return 1;
    }
    return 0;
}
