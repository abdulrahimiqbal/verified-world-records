/*
 * Independent Zero-Dependency ISO C99 Verifier for C_1c (Barnard-Steinerberger).
 *
 * Independently verifies the multi-radius doubled-circle Fourier-phase certificate
 * proving C_1c <= m < 82151/200000 = 0.410755 from scratch using a COMPLETELY
 * DIFFERENT polynomial certification method from the Python Bernstein verifier:
 *   1. Exact 768-bit fixed-point (320 fractional bits) Machin pi enclosure and
 *      exact range-reduced degree-42 Taylor sin/cos enclosures.
 *   2. Exact integer Pythagorean triple verification (a^2 + b^2 = c^2, b > 0, c > 0)
 *      and exact Fejer-Riesz kernel autocorrelation p_j > 0, sum p_j = 1, curvature <= 2B.
 *   3. INDEPENDENT Chebyshev Curvature-Bounded Adaptive Clenshaw Verification:
 *      uses |T_j''(t)| <= j^2(j^2 - 1)/3 on [-1, 1] and outward-rounded Clenshaw
 *      evaluation (ZERO power-basis conversion, ZERO Bernstein bisection!) to prove
 *      every piecewise-linear Pythagorean dual envelope AND P(z) >= P1_min, P2_min.
 *   4. Outward-rounded IEEE-754 interval arithmetic (nextafter) over all 4 cases,
 *      both Legendre-dual subcases (Phi_opp <= tau*delta and Phi_opp > tau*delta),
 *      and all 3,113 bands.
 *   5. Built-in 10/10 planted-error negative controls.
 *
 * Build:
 *   cc -O3 -std=c99 -Wall -Wextra -Werror -o c1c_verify_c99 c1c_verify_c99.c -lm
 *   cc -O1 -g -std=c99 -Wall -Wextra -Werror -fsanitize=address,undefined \
 *      -o c1c_verify_c99_asan c1c_verify_c99.c -lm
 */

#include <ctype.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * 1. Exact 768-bit Fixed-Point Interval Arithmetic (Pure ISO C99)
 * ========================================================================= */

#define NLIMBS 24
#define FRAC_LIMBS 10   /* 320 fractional bits (~96 decimal digits) */

typedef struct {
    int neg;
    uint32_t w[NLIMBS];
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
    }
    FP r = fp_sub_mag(b, a);
    r.neg = b->neg;
    fp_norm(&r);
    return r;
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
    FPIv r = {x, x};
    return r;
}

static FPIv fpiv_add(FPIv a, FPIv b) {
    FPIv r = {fp_add(&a.lo, &b.lo), fp_add(&a.hi, &b.hi)};
    return r;
}

static FPIv fpiv_sub(FPIv a, FPIv b) {
    FPIv r = {fp_sub(&a.lo, &b.hi), fp_sub(&a.hi, &b.lo)};
    return r;
}

static FPIv fpiv_div_u32(FPIv a, uint32_t d) {
    FPIv r;
    uint32_t rem;
    FP qlo = fp_div_u32_mag(&a.lo, d, &rem);
    if (a.lo.neg) {
        if (rem != 0) qlo = fp_add_ulp_mag(&qlo);
        qlo.neg = 1;
        fp_norm(&qlo);
    }
    r.lo = qlo;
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
    FPIv r = {fp_mul_u32_exact(&a.lo, m), fp_mul_u32_exact(&a.hi, m)};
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

/* Exact rational a/b with arbitrary int64 a, uint64 b via two u32-safe divisions or factor */
static FPIv fpiv_rat64(int64_t num, int64_t den) {
    /* Split den if > UINT32_MAX: our denominators are <= 10^10 = 100000 * 100000 */
    if (den <= 0xFFFFFFFFLL) {
        return fpiv_div_u32(fpiv_exact(fp_from_i64(num)), (uint32_t)den);
    }
    /* Factor out powers of 10 or 2 so each step fits in uint32_t */
    FPIv cur = fpiv_exact(fp_from_i64(num));
    int64_t d = den;
    while (d > 0xFFFFFFFFLL && (d % 100000LL == 0)) {
        cur = fpiv_div_u32(cur, 100000u);
        d /= 100000LL;
    }
    while (d > 0xFFFFFFFFLL && (d % 1000LL == 0)) {
        cur = fpiv_div_u32(cur, 1000u);
        d /= 1000LL;
    }
    while (d > 0xFFFFFFFFLL && (d % 2LL == 0)) {
        cur = fpiv_div_u32(cur, 2u);
        d /= 2LL;
    }
    return fpiv_div_u32(cur, (uint32_t)d);
}

static void fp_to_double_bounds(const FP *x, double *lo_out, double *hi_out) {
    if (fp_is_zero(x)) {
        *lo_out = 0.0;
        *hi_out = 0.0;
        return;
    }
    int top = NLIMBS - 1;
    while (top >= 0 && x->w[top] == 0) top--;
    double v = 0.0;
    int low_k = (top - 2 >= 0) ? (top - 2) : 0;
    for (int k = top; k >= low_k; --k)
        v = ldexp(v, 32) + (double)x->w[k];
    v = ldexp(v, 32 * (low_k - FRAC_LIMBS));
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

/* Machin pi in 768-bit fixed-point: pi = 16*atan(1/5) - 4*atan(1/239) */
static FPIv fpiv_atan_inv(uint32_t n) {
    uint32_t n2 = n * n;
    FPIv pow_term = fpiv_div_u32(fpiv_exact(fp_from_u64(1)), n);
    FPIv sum = fpiv_exact(fp_zero());
    /* 36 terms (j=0..35): alternating series, j=35 is negative -> sum is lower bound */
    for (uint32_t j = 0; j < 36; ++j) {
        FPIv term = fpiv_div_u32(pow_term, 2 * j + 1);
        if (j % 2 == 0) sum = fpiv_add(sum, term);
        else sum = fpiv_sub(sum, term);
        pow_term = fpiv_div_u32(pow_term, n2);
    }
    FPIv rem = fpiv_div_u32(pow_term, 73u);
    FPIv res;
    res.lo = sum.lo;
    res.hi = fp_add(&sum.hi, &rem.hi);
    return res;
}

static FPIv fpiv_pi(void) {
    FPIv a = fpiv_atan_inv(5u);
    FPIv b = fpiv_atan_inv(239u);
    return fpiv_sub(fpiv_mul_u32(a, 16u), fpiv_mul_u32(b, 4u));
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

static Iv fpiv_to_iv(FPIv a) {
    double l1, h1, l2, h2;
    fp_to_double_bounds(&a.lo, &l1, &h1);
    fp_to_double_bounds(&a.hi, &l2, &h2);
    Iv r = {l1, h2};
    return r;
}

static Iv iv_exact(double x) { Iv r = {x, x}; return r; }
static Iv iv_add(Iv a, Iv b) { Iv r = {dn(a.lo + b.lo), up(a.hi + b.hi)}; return r; }
static Iv iv_sub(Iv a, Iv b) { Iv r = {dn(a.lo - b.hi), up(a.hi - b.lo)}; return r; }
static Iv iv_neg(Iv a) { Iv r = {-a.hi, -a.lo}; return r; }

static Iv iv_mul(Iv a, Iv b) {
    double p[4] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi};
    double mn = p[0], mx = p[0];
    for (int i = 1; i < 4; ++i) {
        if (p[i] < mn) mn = p[i];
        if (p[i] > mx) mx = p[i];
    }
    Iv r = {dn(mn), up(mx)};
    return r;
}

static Iv iv_sq(Iv a) {
    if (a.lo >= 0.0) { Iv r = {dn(a.lo * a.lo), up(a.hi * a.hi)}; return r; }
    if (a.hi <= 0.0) { Iv r = {dn(a.hi * a.hi), up(a.lo * a.lo)}; return r; }
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    Iv r = {0.0, up(m * m)};
    return r;
}

static Iv iv_div(Iv a, Iv b) {
    /* Requires 0 not in [b.lo, b.hi] */
    double q[4] = {a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi};
    double mn = q[0], mx = q[0];
    for (int i = 1; i < 4; ++i) {
        if (q[i] < mn) mn = q[i];
        if (q[i] > mx) mx = q[i];
    }
    Iv r = {dn(mn), up(mx)};
    return r;
}

static Iv iv_rat(int64_t num, int64_t den) {
    return fpiv_to_iv(fpiv_rat64(num, den));
}

static Iv iv_abs(Iv a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return iv_neg(a);
    double mx = (-a.lo > a.hi) ? -a.lo : a.hi;
    Iv r = {0.0, mx};
    return r;
}

static Iv iv_sqrt(Iv a) {
    double lo = (a.lo <= 0.0) ? 0.0 : dn(sqrt(a.lo));
    double hi = (a.hi <= 0.0) ? 0.0 : up(sqrt(a.hi));
    if (lo < 0.0) lo = 0.0;
    while (lo * lo > a.lo && lo > 0.0) lo = dn(lo);
    while (hi * hi < a.hi) hi = up(hi);
    Iv r = {lo, hi};
    return r;
}

static Iv iv_max(Iv a, Iv b) {
    Iv r = {(a.lo > b.lo) ? a.lo : b.lo, (a.hi > b.hi) ? a.hi : b.hi};
    return r;
}

static Iv iv_min(Iv a, Iv b) {
    Iv r = {(a.lo < b.lo) ? a.lo : b.lo, (a.hi < b.hi) ? a.hi : b.hi};
    return r;
}

/* Exact 768-bit range-reduced sin/cos Taylor evaluation -> outward-rounded Iv */
static FPIv G_PI;
static FPIv G_TWO_PI;

static Iv fpiv_trig_iv(FPIv z, int is_cos) {
    /* Reduce z mod 2*pi using midpoint double to find integer k, then exact 768-bit subtract */
    Iv z_iv = fpiv_to_iv(z);
    Iv tp_iv = fpiv_to_iv(G_TWO_PI);
    double mid_z = 0.5 * (z_iv.lo + z_iv.hi);
    double mid_tp = 0.5 * (tp_iv.lo + tp_iv.hi);
    int64_t k = (int64_t)llround(mid_z / mid_tp);
    FPIv u = z;
    if (k > 0) {
        FPIv shift = fpiv_mul_u32(G_TWO_PI, (uint32_t)k);
        u = fpiv_sub(z, shift);
    } else if (k < 0) {
        FPIv shift = fpiv_mul_u32(G_TWO_PI, (uint32_t)(-k));
        u = fpiv_add(z, shift);
    }
    /* Degree-42 Taylor in 768-bit fixed-point on |u| <= pi */
    FPIv u2 = fpiv_mul(u, u);
    FPIv term = is_cos ? fpiv_exact(fp_from_u64(1)) : u;
    FPIv sum = term;
    uint32_t start = is_cos ? 2u : 3u;
    for (uint32_t j = start; j <= 42u; j += 2u) {
        term = fpiv_mul(term, u2);
        term = fpiv_div_u32(term, (j - 1u) * j);
        uint32_t idx = j / 2u;
        if (idx % 2u == 0u) sum = fpiv_add(sum, term);
        else sum = fpiv_sub(sum, term);
    }
    /* Conservative remainder: |u|^43 / 43! < 4^43 / 43! < 1e-26 -> add 1e-24 */
    FPIv rem = fpiv_rat64(1, 1000000000000LL);
    rem = fpiv_div_u32(rem, 1000000000u);
    sum.lo = fp_sub(&sum.lo, &rem.hi);
    sum.hi = fp_add(&sum.hi, &rem.hi);
    Iv out = fpiv_to_iv(sum);
    if (out.lo < -1.0) out.lo = -1.0;
    if (out.hi > 1.0) out.hi = 1.0;
    return out;
}

static Iv phi_iv(FPIv x_fp, FPIv z_fp) {
    Iv c = fpiv_trig_iv(fpiv_mul(x_fp, z_fp), 1);
    return iv_sub(iv_exact(1.0), c);
}

/* =========================================================================
 * 3. Minimal Recursive-Descent JSON Parser for C_1c Certificate
 * ========================================================================= */

#define MAX_KERN 64
#define MAX_DEG  64
#define MAX_DUALS 12
#define MAX_SEGS 24
#define MAX_CASES 8

typedef struct {
    int64_t num;
    int64_t den;
} Rat;

typedef struct {
    int n_pyth;
    Rat knots[MAX_SEGS + 1];
    int64_t pyth[MAX_SEGS][3];
    int n_coeffs;
    int64_t coeffs[MAX_DEG + 4];
} DualSpec;

typedef struct {
    char name[32];
    Rat r, R_max, R_test_cap, p_tilde_max, eta_v, tau, beta;
    Rat t_cut, z_cut, z0, a_floor, a_dbl, a_mid;
    int allow_middle_ord;
    int64_t g_den, g_lo_idx, g_hi_idx;
    int n_duals;
    DualSpec duals[MAX_DUALS];
} CaseSpec;

typedef struct {
    char schema[64];
    Rat m, x, B, U, s1, P1_min, s2, P2_min;
    int64_t dual_scale;
    int dual_deg;
    int n_w;
    int64_t kernel_w[MAX_KERN];
    int n_cases;
    CaseSpec cases[MAX_CASES];
} Cert;

typedef struct {
    const char *s;
    size_t pos;
    size_t len;
} JParse;

static void j_ws(JParse *p) {
    while (p->pos < p->len && isspace((unsigned char)p->s[p->pos])) p->pos++;
}

static int j_expect(JParse *p, char c) {
    j_ws(p);
    if (p->pos < p->len && p->s[p->pos] == c) { p->pos++; return 1; }
    return 0;
}

static int j_str(JParse *p, char *buf, size_t cap) {
    j_ws(p);
    if (p->pos >= p->len || p->s[p->pos] != '"') return 0;
    p->pos++;
    size_t n = 0;
    while (p->pos < p->len && p->s[p->pos] != '"') {
        if (p->s[p->pos] == '\\' && p->pos + 1 < p->len) p->pos++;
        if (n + 1 < cap) buf[n++] = p->s[p->pos];
        p->pos++;
    }
    if (p->pos >= p->len || p->s[p->pos] != '"') return 0;
    p->pos++;
    buf[n] = '\0';
    return 1;
}

static int j_i64(JParse *p, int64_t *out) {
    j_ws(p);
    if (p->pos >= p->len) return 0;
    char *end = NULL;
    long long v = strtoll(p->s + p->pos, &end, 10);
    if (end == p->s + p->pos) return 0;
    p->pos = (size_t)(end - p->s);
    *out = (int64_t)v;
    return 1;
}

static int j_bool(JParse *p, int *out) {
    j_ws(p);
    if (p->pos + 4 <= p->len && strncmp(p->s + p->pos, "true", 4) == 0) {
        p->pos += 4; *out = 1; return 1;
    }
    if (p->pos + 5 <= p->len && strncmp(p->s + p->pos, "false", 5) == 0) {
        p->pos += 5; *out = 0; return 1;
    }
    return 0;
}

static int j_parse_dual(JParse *p, DualSpec *d) {
    memset(d, 0, sizeof(*d));
    if (!j_expect(p, '{')) return 0;
    for (;;) {
        j_ws(p);
        if (j_expect(p, '}')) return 1;
        char key[64];
        if (!j_str(p, key, sizeof(key)) || !j_expect(p, ':')) return 0;
        if (strcmp(key, "knots") == 0) {
            if (!j_expect(p, '[')) return 0;
            int k = 0;
            for (;;) {
                j_ws(p);
                if (j_expect(p, ']')) break;
                if (k > MAX_SEGS) return 0;
                if (!j_expect(p, '[') || !j_i64(p, &d->knots[k].num) || !j_expect(p, ',') || !j_i64(p, &d->knots[k].den) || !j_expect(p, ']')) return 0;
                k++;
                j_expect(p, ',');
            }
            d->n_pyth = k - 1;
        } else if (strcmp(key, "pyth_triples") == 0) {
            if (!j_expect(p, '[')) return 0;
            int k = 0;
            for (;;) {
                j_ws(p);
                if (j_expect(p, ']')) break;
                if (k >= MAX_SEGS) return 0;
                if (!j_expect(p, '[') || !j_i64(p, &d->pyth[k][0]) || !j_expect(p, ',') || !j_i64(p, &d->pyth[k][1]) || !j_expect(p, ',') || !j_i64(p, &d->pyth[k][2]) || !j_expect(p, ']')) return 0;
                k++;
                j_expect(p, ',');
            }
        } else if (strcmp(key, "coeffs") == 0) {
            if (!j_expect(p, '[')) return 0;
            int k = 0;
            for (;;) {
                j_ws(p);
                if (j_expect(p, ']')) break;
                if (k >= MAX_DEG + 4) return 0;
                if (!j_i64(p, &d->coeffs[k++])) return 0;
                j_expect(p, ',');
            }
            d->n_coeffs = k;
        } else {
            return 0;
        }
        j_expect(p, ',');
    }
}

static int j_parse_case(JParse *p, CaseSpec *c) {
    memset(c, 0, sizeof(*c));
    if (!j_expect(p, '{')) return 0;
    for (;;) {
        j_ws(p);
        if (j_expect(p, '}')) return 1;
        char key[64];
        if (!j_str(p, key, sizeof(key)) || !j_expect(p, ':')) return 0;
        if (strcmp(key, "name") == 0) { if (!j_str(p, c->name, sizeof(c->name))) return 0; }
        else if (strcmp(key, "r_num") == 0) { if (!j_i64(p, &c->r.num)) return 0; }
        else if (strcmp(key, "r_den") == 0) { if (!j_i64(p, &c->r.den)) return 0; }
        else if (strcmp(key, "R_max_num") == 0) { if (!j_i64(p, &c->R_max.num)) return 0; }
        else if (strcmp(key, "R_max_den") == 0) { if (!j_i64(p, &c->R_max.den)) return 0; }
        else if (strcmp(key, "R_test_cap_num") == 0) { if (!j_i64(p, &c->R_test_cap.num)) return 0; }
        else if (strcmp(key, "R_test_cap_den") == 0) { if (!j_i64(p, &c->R_test_cap.den)) return 0; }
        else if (strcmp(key, "p_tilde_max_num") == 0) { if (!j_i64(p, &c->p_tilde_max.num)) return 0; }
        else if (strcmp(key, "p_tilde_max_den") == 0) { if (!j_i64(p, &c->p_tilde_max.den)) return 0; }
        else if (strcmp(key, "eta_v_num") == 0) { if (!j_i64(p, &c->eta_v.num)) return 0; }
        else if (strcmp(key, "eta_v_den") == 0) { if (!j_i64(p, &c->eta_v.den)) return 0; }
        else if (strcmp(key, "tau_num") == 0) { if (!j_i64(p, &c->tau.num)) return 0; }
        else if (strcmp(key, "tau_den") == 0) { if (!j_i64(p, &c->tau.den)) return 0; }
        else if (strcmp(key, "beta_num") == 0) { if (!j_i64(p, &c->beta.num)) return 0; }
        else if (strcmp(key, "beta_den") == 0) { if (!j_i64(p, &c->beta.den)) return 0; }
        else if (strcmp(key, "t_cut_num") == 0) { if (!j_i64(p, &c->t_cut.num)) return 0; }
        else if (strcmp(key, "t_cut_den") == 0) { if (!j_i64(p, &c->t_cut.den)) return 0; }
        else if (strcmp(key, "z_cut_num") == 0) { if (!j_i64(p, &c->z_cut.num)) return 0; }
        else if (strcmp(key, "z_cut_den") == 0) { if (!j_i64(p, &c->z_cut.den)) return 0; }
        else if (strcmp(key, "z0_num") == 0) { if (!j_i64(p, &c->z0.num)) return 0; }
        else if (strcmp(key, "z0_den") == 0) { if (!j_i64(p, &c->z0.den)) return 0; }
        else if (strcmp(key, "a_floor_num") == 0) { if (!j_i64(p, &c->a_floor.num)) return 0; }
        else if (strcmp(key, "a_floor_den") == 0) { if (!j_i64(p, &c->a_floor.den)) return 0; }
        else if (strcmp(key, "a_dbl_num") == 0) { if (!j_i64(p, &c->a_dbl.num)) return 0; }
        else if (strcmp(key, "a_dbl_den") == 0) { if (!j_i64(p, &c->a_dbl.den)) return 0; }
        else if (strcmp(key, "a_mid_num") == 0) { if (!j_i64(p, &c->a_mid.num)) return 0; }
        else if (strcmp(key, "a_mid_den") == 0) { if (!j_i64(p, &c->a_mid.den)) return 0; }
        else if (strcmp(key, "allow_middle_ord") == 0) { if (!j_bool(p, &c->allow_middle_ord)) return 0; }
        else if (strcmp(key, "g_den") == 0) { if (!j_i64(p, &c->g_den)) return 0; }
        else if (strcmp(key, "g_lo_idx") == 0) { if (!j_i64(p, &c->g_lo_idx)) return 0; }
        else if (strcmp(key, "g_hi_idx") == 0) { if (!j_i64(p, &c->g_hi_idx)) return 0; }
        else if (strcmp(key, "duals") == 0) {
            if (!j_expect(p, '[')) return 0;
            for (;;) {
                j_ws(p);
                if (j_expect(p, ']')) break;
                if (c->n_duals >= MAX_DUALS) return 0;
                if (!j_parse_dual(p, &c->duals[c->n_duals++])) return 0;
                j_expect(p, ',');
            }
        } else {
            return 0;
        }
        j_expect(p, ',');
    }
}

static int parse_cert_json(const char *txt, size_t len, Cert *out) {
    memset(out, 0, sizeof(*out));
    JParse p = {txt, 0, len};
    if (!j_expect(&p, '{')) return 0;
    for (;;) {
        j_ws(&p);
        if (j_expect(&p, '}')) return 1;
        char key[64];
        if (!j_str(&p, key, sizeof(key)) || !j_expect(&p, ':')) return 0;
        int64_t tmp = 0;
        if (strcmp(key, "schema") == 0) { if (!j_str(&p, out->schema, sizeof(out->schema))) return 0; }
        else if (strcmp(key, "m_num") == 0) { if (!j_i64(&p, &out->m.num)) return 0; }
        else if (strcmp(key, "m_den") == 0) { if (!j_i64(&p, &out->m.den)) return 0; }
        else if (strcmp(key, "x_num") == 0) { if (!j_i64(&p, &out->x.num)) return 0; }
        else if (strcmp(key, "x_den") == 0) { if (!j_i64(&p, &out->x.den)) return 0; }
        else if (strcmp(key, "B_num") == 0) { if (!j_i64(&p, &out->B.num)) return 0; }
        else if (strcmp(key, "B_den") == 0) { if (!j_i64(&p, &out->B.den)) return 0; }
        else if (strcmp(key, "U_num") == 0) { if (!j_i64(&p, &out->U.num)) return 0; }
        else if (strcmp(key, "U_den") == 0) { if (!j_i64(&p, &out->U.den)) return 0; }
        else if (strcmp(key, "s1_num") == 0) { if (!j_i64(&p, &out->s1.num)) return 0; }
        else if (strcmp(key, "s1_den") == 0) { if (!j_i64(&p, &out->s1.den)) return 0; }
        else if (strcmp(key, "P1_min_num") == 0) { if (!j_i64(&p, &out->P1_min.num)) return 0; }
        else if (strcmp(key, "P1_min_den") == 0) { if (!j_i64(&p, &out->P1_min.den)) return 0; }
        else if (strcmp(key, "s2_num") == 0) { if (!j_i64(&p, &out->s2.num)) return 0; }
        else if (strcmp(key, "s2_den") == 0) { if (!j_i64(&p, &out->s2.den)) return 0; }
        else if (strcmp(key, "P2_min_num") == 0) { if (!j_i64(&p, &out->P2_min.num)) return 0; }
        else if (strcmp(key, "P2_min_den") == 0) { if (!j_i64(&p, &out->P2_min.den)) return 0; }
        else if (strcmp(key, "dual_scale") == 0) { if (!j_i64(&p, &out->dual_scale)) return 0; }
        else if (strcmp(key, "dual_deg") == 0) { if (!j_i64(&p, &tmp)) return 0; out->dual_deg = (int)tmp; }
        else if (strcmp(key, "kernel_w") == 0) {
            if (!j_expect(&p, '[')) return 0;
            for (;;) {
                j_ws(&p);
                if (j_expect(&p, ']')) break;
                if (out->n_w >= MAX_KERN) return 0;
                if (!j_i64(&p, &out->kernel_w[out->n_w++])) return 0;
                j_expect(&p, ',');
            }
        } else if (strcmp(key, "cases") == 0) {
            if (!j_expect(&p, '[')) return 0;
            for (;;) {
                j_ws(&p);
                if (j_expect(&p, ']')) break;
                if (out->n_cases >= MAX_CASES) return 0;
                if (!j_parse_case(&p, &out->cases[out->n_cases++])) return 0;
                j_expect(&p, ',');
            }
        } else {
            return 0;
        }
        j_expect(&p, ',');
    }
}

/* =========================================================================
 * 4. Independent Chebyshev Curvature-Bounded Adaptive Clenshaw Certifier
 * ========================================================================= */

/* Evaluate sum_{j=0}^d c[j] * T_j(t) via outward-rounded Clenshaw recurrence */
static Iv clenshaw_eval(const Iv *c, int d, Iv t) {
    Iv b1 = iv_exact(0.0);
    Iv b2 = iv_exact(0.0);
    Iv two_t = iv_mul(iv_exact(2.0), t);
    for (int j = d; j >= 1; --j) {
        Iv b0 = iv_add(iv_sub(iv_mul(two_t, b1), b2), c[j]);
        b2 = b1;
        b1 = b0;
    }
    return iv_add(iv_sub(iv_mul(t, b1), b2), c[0]);
}

/*
 * Certify g(t) = A_lin - B_lin * t + sum_{j=0}^d c[j] * T_j(t) >= 0 on [lo, hi]
 * using the Markov/Chebyshev second-derivative bound:
 *   |g''(t)| <= M_curv = sum_{j=2}^d |c[j]| * j^2 * (j^2 - 1) / 3
 * and linear interpolation remainder on every subcell [a, b]:
 *   g(t) >= min(g(a), g(b)) - M_curv * (b - a)^2 / 8.
 */
static int certify_cheb_nonneg_curvature(
    const Iv *c, int d, Iv A_lin, Iv B_lin,
    double lo, double hi, int *cells_out
) {
    if (!(lo < hi)) return 0;
    /* Compute outward upper bound on M_curv */
    Iv M_curv = iv_exact(0.0);
    for (int j = 2; j <= d; ++j) {
        double j2 = (double)j * (double)j;
        Iv bound_j = iv_div(iv_exact(j2 * (j2 - 1.0)), iv_exact(3.0));
        M_curv = iv_add(M_curv, iv_mul(iv_abs(c[j]), bound_j));
    }
    double M_hi = M_curv.hi;

    /* Adaptive stack of intervals [a, b] */
    typedef struct { double a, b; int depth; } Cell;
    Cell stack[8192];
    int sp = 0;
    stack[sp++] = (Cell){lo, hi, 0};
    int cells = 0;

    while (sp > 0) {
        Cell cur = stack[--sp];
        Iv ta = iv_exact(cur.a);
        Iv tb = iv_exact(cur.b);
        Iv ga = iv_add(iv_sub(A_lin, iv_mul(B_lin, ta)), clenshaw_eval(c, d, ta));
        Iv gb = iv_add(iv_sub(A_lin, iv_mul(B_lin, tb)), clenshaw_eval(c, d, tb));
        if (ga.lo < 0.0 || gb.lo < 0.0) return 0;

        double h = up(cur.b - cur.a);
        double rem = up(up(M_hi * up(h * h)) / 8.0);
        double min_end = (ga.lo < gb.lo) ? ga.lo : gb.lo;
        if (dn(min_end - rem) >= 0.0) {
            cells++;
            continue;
        }
        if (cur.depth >= 24 || sp + 2 >= 8192) return 0;
        double mid = 0.5 * (cur.a + cur.b);
        if (!(cur.a < mid && mid < cur.b)) return 0;
        stack[sp++] = (Cell){mid, cur.b, cur.depth + 1};
        stack[sp++] = (Cell){cur.a, mid, cur.depth + 1};
    }
    if (cells_out) *cells_out += cells;
    return 1;
}

/* =========================================================================
 * 5. Full Exact-Interval Verification of Certificate
 * ========================================================================= */

typedef struct {
    int ok;
    char err[256];
    int total_clenshaw_cells;
    int total_bands;
    double worst_margin;
} VerifyReport;

#define REQ(cond, msg) do { if (!(cond)) { rep->ok = 0; snprintf(rep->err, sizeof(rep->err), "%s", (msg)); return 0; } } while (0)

static int verify_cert(const Cert *cert, int verbose, VerifyReport *rep) {
    memset(rep, 0, sizeof(*rep));
    rep->worst_margin = 1e9;

    REQ(strcmp(cert->schema, "c1c_doubled_circle_v2_fourier_phase") == 0, "unexpected schema");
    REQ(cert->m.den > 0 && cert->x.den > 0 && cert->B.den > 0 && cert->U.den > 0, "positive denominators");
    /* Strict improvement over live WR 82151/200000: m_num * 200000 < 82151 * m_den */
    REQ((__int128)cert->m.num * 200000 < (__int128)82151 * cert->m.den, "m must strictly beat 82151/200000");
    REQ((__int128)cert->m.num * 10000 > (__int128)4107 * cert->m.den, "m sanity lower bound");
    REQ(cert->dual_scale > 0 && cert->dual_deg >= 14 && cert->dual_deg <= MAX_DEG, "dual_scale/deg");

    Iv m = iv_rat(cert->m.num, cert->m.den);
    FPIv x_fp = fpiv_rat64(cert->x.num, cert->x.den);
    Iv x = fpiv_to_iv(x_fp);
    Iv B = iv_rat(cert->B.num, cert->B.den);
    Iv U = iv_rat(cert->U.num, cert->U.den);
    Iv pi = fpiv_to_iv(G_PI);
    Iv L0 = iv_div(iv_mul(iv_exact(2.0), pi), x);
    REQ(L0.lo > 1.398 && L0.hi < 1.399, "L0 range");
    REQ(2.0 * L0.lo > 2.0, "2*L0 > 2");

    /* Fourier mode caps s_j = 1 - 2m + 2m * sin(x*j)/(x*j) */
    Iv caps[MAX_DEG + 1];
    Iv cap2_1 = iv_exact(0.0);
    for (int j = 1; j <= cert->dual_deg; ++j) {
        FPIv xj_fp = fpiv_mul_u32(x_fp, (uint32_t)j);
        Iv sin_xj = fpiv_trig_iv(xj_fp, 0);
        Iv xj = fpiv_to_iv(xj_fp);
        Iv sj = iv_add(iv_sub(iv_exact(1.0), iv_mul(iv_exact(2.0), m)),
                       iv_div(iv_mul(iv_mul(iv_exact(2.0), m), sin_xj), xj));
        REQ(sj.lo > 0.0, "positive cap2");
        if (j == 1) cap2_1 = sj;
        caps[j] = iv_sqrt(sj);
    }
    Iv delta = cap2_1;

    /* Exact Fejer-Riesz kernel p_j */
    REQ(cert->n_w >= 2 && cert->n_w <= MAX_KERN && cert->n_w - 1 <= cert->dual_deg, "kernel_w size");
    __int128 S_w = 0;
    for (int i = 0; i < cert->n_w; ++i) S_w += cert->kernel_w[i];
    REQ(S_w != 0, "nonzero kernel_w sum");
    __int128 S2 = S_w * S_w;
    Iv p[MAX_KERN];
    __int128 sum_num = 0;
    for (int i = 0; i < cert->n_w; ++i) {
        __int128 ac = 0;
        for (int k = 0; k + i < cert->n_w; ++k)
            ac += (__int128)cert->kernel_w[k] * (__int128)cert->kernel_w[k + i];
        if (i > 0) ac *= 2;
        REQ(ac > 0, "kernel positive Fourier coeff");
        sum_num += ac;
        /* Convert exact ratio ac / S2 to outward Iv */
        double q_approx = (double)ac / (double)S2;
        p[i] = (Iv){dn(dn(q_approx)), up(up(q_approx))};
    }
    REQ(sum_num == S2, "kernel normalization sum p_j == 1");

    /* Curvature check sum p_j (j x)^2 <= 2 B */
    Iv curv = iv_exact(0.0);
    for (int j = 1; j < cert->n_w; ++j) {
        Iv jx = iv_mul(iv_exact((double)j), x);
        curv = iv_add(curv, iv_mul(p[j], iv_sq(jx)));
    }
    REQ(curv.hi <= iv_mul(iv_exact(2.0), B).lo, "kernel curvature B");

    Iv u = p[0];
    for (int j = 2; j < cert->n_w; ++j)
        u = iv_add(u, iv_mul(p[j], caps[j]));
    Iv U_exact = iv_add(u, iv_mul(p[1], caps[1]));
    REQ(u.lo > 0.4 && U_exact.hi < U.lo, "uniform cap U");

    /* 2-step extended window check via independent Clenshaw curvature certifier */
    Iv s_mid = iv_rat(1, 20);
    Iv s_ord = iv_rat(9, 200);
    Iv beta_ord = iv_exact(210.0);
    FPIv s1_fp = fpiv_rat64(cert->s1.num, cert->s1.den);
    FPIv s2_fp = fpiv_rat64(cert->s2.num, cert->s2.den);
    Iv s1 = fpiv_to_iv(s1_fp);
    Iv s2 = fpiv_to_iv(s2_fp);
    Iv P1_min = iv_rat(cert->P1_min.num, cert->P1_min.den);
    Iv P2_min = iv_rat(cert->P2_min.num, cert->P2_min.den);
    REQ(s_mid.hi < s1.lo && s1.hi < s2.lo && iv_mul(x, s2).hi < pi.lo, "2-step window order");
    REQ(P2_min.lo > 0.0 && P2_min.hi < P1_min.lo && P1_min.hi < 1.0, "P1_min/P2_min range");

    Iv P_shift1[MAX_KERN], P_shift2[MAX_KERN];
    for (int j = 0; j < cert->n_w; ++j) { P_shift1[j] = p[j]; P_shift2[j] = p[j]; }
    P_shift1[0] = iv_sub(P_shift1[0], P1_min);
    P_shift2[0] = iv_sub(P_shift2[0], P2_min);
    Iv cos_s1 = fpiv_trig_iv(fpiv_mul(x_fp, s1_fp), 1);
    Iv cos_s2 = fpiv_trig_iv(fpiv_mul(x_fp, s2_fp), 1);
    REQ(certify_cheb_nonneg_curvature(P_shift1, cert->n_w - 1, iv_exact(0.0), iv_exact(0.0), cos_s1.lo, 1.0, &rep->total_clenshaw_cells), "P >= P1_min failed");
    REQ(certify_cheb_nonneg_curvature(P_shift2, cert->n_w - 1, iv_exact(0.0), iv_exact(0.0), cos_s2.lo, 1.0, &rep->total_clenshaw_cells), "P >= P2_min failed");

    /* Verify multi-radius monotone ladder */
    REQ(cert->n_cases >= 2 && cert->n_cases <= MAX_CASES, "cases count");
    Rat prev_r = {0, 1};
    Iv prev_floor = iv_exact(0.0);

    for (int ci = 0; ci < cert->n_cases; ++ci) {
        const CaseSpec *cs = &cert->cases[ci];
        REQ(cs->r.num > 0 && cs->r.den > 0 && cs->R_max.den > 0 && cs->R_test_cap.den > 0, "case positive dens");
        FPIv r_fp = fpiv_rat64(cs->r.num, cs->r.den);
        FPIv Rmax_fp = fpiv_rat64(cs->R_max.num, cs->R_max.den);
        FPIv Rtc_fp = fpiv_rat64(cs->R_test_cap.num, cs->R_test_cap.den);
        FPIv zcut_fp = fpiv_rat64(cs->z_cut.num, cs->z_cut.den);
        FPIv z0_fp = fpiv_rat64(cs->z0.num, cs->z0.den);

        Iv r = fpiv_to_iv(r_fp);
        Iv R_max = fpiv_to_iv(Rmax_fp);
        Iv R_test_cap = fpiv_to_iv(Rtc_fp);
        Iv p_tilde_max = iv_rat(cs->p_tilde_max.num, cs->p_tilde_max.den);
        Iv eta_v = iv_rat(cs->eta_v.num, cs->eta_v.den);
        Iv tau = iv_rat(cs->tau.num, cs->tau.den);
        Iv beta = iv_rat(cs->beta.num, cs->beta.den);
        Iv t_cut = iv_rat(cs->t_cut.num, cs->t_cut.den);
        Iv z_cut = fpiv_to_iv(zcut_fp);
        Iv z0 = fpiv_to_iv(z0_fp);
        Iv a_floor = iv_rat(cs->a_floor.num, cs->a_floor.den);
        Iv a_dbl = iv_rat(cs->a_dbl.num, cs->a_dbl.den);
        Iv a_mid = iv_rat(cs->a_mid.num, cs->a_mid.den);

        REQ(r.lo > 0.0 && r.hi < R_max.lo && eta_v.lo > 0.0 && eta_v.hi < 1.0, "r/R_max/eta_v");
        REQ(tau.lo > 0.0 && tau.hi < 1.0 && beta.lo >= 0.0, "tau/beta");
        REQ(cs->g_den > 0 && cs->g_lo_idx >= 0 && cs->g_lo_idx < cs->g_hi_idx, "g range");
        REQ(a_floor.lo >= 0.17 - 1e-15 && a_floor.hi <= a_dbl.lo + 1e-15 && a_dbl.hi < u.lo, "a_floor/a_dbl");

        if (ci == 0) {
            REQ(cs->g_lo_idx == 0, "first case must start at g=0");
        } else {
            REQ((__int128)cs->r.num * prev_r.den < (__int128)prev_r.num * cs->r.den, "non-monotone radii");
            REQ(iv_rat(cs->g_lo_idx, cs->g_den).hi <= iv_sub(u, prev_floor).lo, "g_lo gap");
        }
        REQ(iv_rat(cs->g_hi_idx, cs->g_den).lo >= iv_sub(U, a_floor).hi, "g_hi coverage");
        if (ci == cert->n_cases - 1) {
            REQ(cs->a_floor.num * 100 == 17 * cs->a_floor.den && cs->allow_middle_ord, "final case coverage");
        }
        prev_r = cs->r;
        prev_floor = a_floor;

        /* Opposite lift separation and trig dual cutoff */
        REQ(iv_sub(iv_sub(L0, z_cut), r).lo > 1.0, "opposite lift separation");
        REQ(iv_add(z_cut, r).hi < iv_div(L0, iv_exact(2.0)).lo, "z_cut + r < L0/2");
        Iv cos_zcut = fpiv_trig_iv(fpiv_mul(x_fp, zcut_fp), 1);
        REQ(cos_zcut.hi < t_cut.lo, "cos(x*z_cut) < t_cut");
        REQ(iv_mul(x, z_cut).hi < pi.lo, "z_cut < L0/2");

        Iv cxr = fpiv_trig_iv(fpiv_mul(x_fp, r_fp), 1);
        Iv sxr = fpiv_trig_iv(fpiv_mul(x_fp, r_fp), 0);
        Iv b = iv_sub(iv_exact(1.0), cxr);
        REQ(cxr.lo > 0.0 && sxr.lo > 0.0 && b.lo > 0.0 && b.hi < 1.0, "b/cxr/sxr range");
        Iv inv_b = iv_div(iv_exact(1.0), b);
        REQ(inv_b.lo > iv_sq(p[1]).hi, "completion of square");
        Iv e = iv_mul(iv_rat(4, 3), iv_mul(m, r));
        Iv J = iv_sub(iv_add(iv_sub(iv_exact(1.0), iv_mul(iv_exact(2.0), m)), e), iv_div(delta, b));
        REQ(J.lo > 0.17, "J > 0.17");

        /* Certify all piecewise-linear Pythagorean duals via INDEPENDENT Clenshaw curvature method */
        Iv width = iv_div(iv_sq(iv_mul(x, r)), iv_exact(2.0));
        REQ(iv_sub(iv_exact(1.0), width).hi < cxr.lo, "1 - kappa < cos(x*r)");
        REQ(cs->n_duals >= 1, "empty duals");

        Iv line_ic[MAX_DUALS], line_sl[MAX_DUALS];
        for (int di = 0; di < cs->n_duals; ++di) {
            const DualSpec *du = &cs->duals[di];
            REQ(du->n_coeffs == cert->dual_deg + 2, "dual coeff count");
            REQ(du->n_pyth >= 1 && du->n_pyth <= MAX_SEGS, "pyth segment count");
            REQ(du->knots[0].num * cs->t_cut.den == cs->t_cut.num * du->knots[0].den, "first knot == t_cut");
            int64_t h_raw = du->coeffs[cert->dual_deg + 1];
            REQ(h_raw >= 0, "negative dual slope");

            Iv neg_w[MAX_DEG + 1];
            Iv ic = iv_rat(du->coeffs[0], cert->dual_scale);
            neg_w[0] = iv_neg(ic);
            for (int j = 1; j <= cert->dual_deg; ++j) {
                Iv wj = iv_rat(du->coeffs[j], cert->dual_scale);
                neg_w[j] = iv_neg(wj);
                ic = iv_sub(ic, iv_mul(iv_abs(wj), caps[j]));
            }
            Iv h = iv_rat(h_raw, cert->dual_scale);
            line_ic[di] = ic;
            line_sl[di] = h;

            /* Build exact ordered edges: [-1, knots[0..n_pyth], 1 - width, 1] */
            double edges_lo[MAX_SEGS + 4], edges_hi[MAX_SEGS + 4];
            int n_edges = du->n_pyth + 4;
            edges_lo[0] = edges_hi[0] = -1.0;
            for (int k = 0; k <= du->n_pyth; ++k) {
                Iv ek = iv_rat(du->knots[k].num, du->knots[k].den);
                edges_lo[k + 1] = ek.lo;
                edges_hi[k + 1] = ek.hi;
            }
            Iv one_m_w = iv_sub(iv_exact(1.0), width);
            edges_lo[du->n_pyth + 2] = one_m_w.lo;
            edges_hi[du->n_pyth + 2] = one_m_w.hi;
            edges_lo[du->n_pyth + 3] = edges_hi[du->n_pyth + 3] = 1.0;

            for (int seg = 0; seg < n_edges - 1; ++seg) {
                REQ(edges_hi[seg] < edges_lo[seg + 1], "knot order");
                Iv A_lin = iv_exact(0.0), B_lin = iv_exact(0.0);
                if (seg >= 1 && seg <= du->n_pyth) {
                    int64_t pa = du->pyth[seg - 1][0];
                    int64_t pb = du->pyth[seg - 1][1];
                    int64_t pc = du->pyth[seg - 1][2];
                    REQ(pb > 0 && pc > 0 && (__int128)pa * pa + (__int128)pb * pb == (__int128)pc * pc, "invalid Pythagorean triple");
                    Iv t0 = iv_rat(pa, pc);
                    Iv s0 = iv_rat(pb, pc);
                    A_lin = iv_sub(iv_exact(1.0), iv_div(sxr, s0));
                    B_lin = iv_sub(cxr, iv_mul(iv_div(t0, s0), sxr));
                } else if (seg == n_edges - 2) {
                    /* -h * K(t) = h * (1/width - 1) - (h/width) * t */
                    A_lin = iv_mul(h, iv_sub(iv_div(iv_exact(1.0), width), iv_exact(1.0)));
                    B_lin = iv_div(h, width);
                }
                /* Enclose endpoints outward: check on [edges_lo[seg], edges_hi[seg+1]] */
                REQ(certify_cheb_nonneg_curvature(neg_w, cert->dual_deg, A_lin, B_lin, edges_lo[seg], edges_hi[seg + 1], &rep->total_clenshaw_cells), "Chebyshev curvature certification failed");
            }
        }

        /* Lemma 1 checks */
        Iv r2 = iv_sq(r);
        Iv two_r = iv_mul(iv_exact(2.0), r);
        REQ(two_r.hi < s_mid.lo, "2r < s_mid");
        REQ(B.hi < iv_div(iv_exact(1.0), iv_mul(iv_exact(4.0), r2)).lo, "B < 1/(4r^2)");
        Iv one_m_4Br2 = iv_sub(iv_exact(1.0), iv_mul(iv_exact(4.0), iv_mul(B, r2)));
        REQ(iv_mul(iv_rat(3, 2), one_m_4Br2).lo > 1.0, "one active");
        REQ(iv_mul(iv_rat(3, 4), U).hi <= iv_mul(a_mid, one_m_4Br2).lo, "overlapping windows");
        Iv sep_lhs = iv_sub(iv_div(U, iv_sub(iv_exact(1.0), iv_mul(B, iv_sq(iv_add(r, iv_div(s_mid, iv_exact(2.0))))))), a_mid);
        Iv sep_rhs = iv_mul(a_mid, iv_sub(iv_exact(1.0), iv_mul(B, iv_sq(s_mid))));
        REQ(sep_lhs.hi <= sep_rhs.lo, "separated windows");
        if (cs->allow_middle_ord) {
            REQ(beta_ord.hi < iv_div(iv_exact(1.0), iv_mul(iv_exact(4.0), r2)).lo, "beta_ord < 1/(4r^2)");
            Iv sm_two = iv_mul(iv_exact(2.0), iv_mul(iv_sub(iv_exact(1.0), iv_mul(beta_ord, iv_sq(s_ord))),
                                                     iv_sub(iv_exact(1.0), iv_mul(B, iv_sq(iv_add(r, iv_div(s_ord, iv_exact(2.0))))))));
            REQ(sm_two.lo > 1.0, "small two windows");
        }
        REQ(iv_sq(iv_rat(1052, 1000)).lo > iv_mul(iv_sq(iv_rat(4, 5)), iv_mul(iv_sq(iv_rat(6, 5)), iv_rat(6, 5))).hi, "peak factor");

        /* Window radius bounds */
        Iv Lm1 = iv_sub(L0, iv_exact(1.0));
        REQ(iv_add(s2, R_max).hi < Lm1.lo && iv_add(z0, R_max).hi < Lm1.lo, "s2/z0 + R_max < L0 - 1");
        if (cs->allow_middle_ord) {
            Iv R_ord = iv_sqrt(iv_mul(iv_exact(2.0), r2));
            REQ(s_ord.lo > R_ord.hi && iv_add(z0, R_ord).hi < Lm1.lo, "R_ord range");
            /* Use conservative upper bound R_ord.hi for phi_lo */
            FPIv rord_fp = fpiv_rat64((int64_t)ceil(R_ord.hi * 1e9), 1000000000LL);
            Iv phi_un = phi_iv(x_fp, fpiv_sub(fpiv_rat64(9, 200), rord_fp));
            Iv phi_uf = phi_iv(x_fp, fpiv_sub(z0_fp, rord_fp));
            REQ(delta.hi < iv_mul(e, phi_un).lo && phi_uf.lo > 0.5, "unfolded near/far excess");
        }

        /* Fourier-phase Lemma 4 prerequisites */
        Iv z_rect = iv_add(iv_sub(iv_div(L0, iv_exact(2.0)), z0), r);
        REQ(z_rect.hi < Lm1.lo, "z_rect < L0 - 1");
        REQ(iv_mul(x, z_rect).hi < pi.lo, "x * z_rect < pi");
        REQ(iv_add(z_rect, two_r).hi < iv_sub(L0, R_test_cap).lo, "z_rect + 2r < L0 - R_test_cap");
        REQ(iv_mul(x, R_test_cap).hi < iv_div(pi, iv_exact(2.0)).lo, "x * R_test_cap < pi/2");
        Iv c_curv = iv_div(phi_iv(x_fp, Rtc_fp), iv_sq(R_test_cap));

        /* Exact phi lower bounds */
        FPIv z05_fp = fpiv_sub(fpiv_rat64(1, 20), Rmax_fp);
        FPIv zs1_fp = fpiv_sub(s1_fp, Rmax_fp);
        FPIv zs2_fp = fpiv_sub(s2_fp, Rmax_fp);
        FPIv zlf_fp = fpiv_sub(fpiv_sub(z0_fp, r_fp), Rmax_fp);
        FPIv zvr_fp = fpiv_sub(fpiv_sub(z0_fp, fpiv_mul_u32(r_fp, 2u)), Rtc_fp);
        Iv half_L = iv_div(L0, iv_exact(2.0));
        REQ(fpiv_to_iv(z05_fp).lo > 0.0 && fpiv_to_iv(zs1_fp).lo > 0.0 && fpiv_to_iv(zs2_fp).lo > 0.0 &&
            fpiv_to_iv(zlf_fp).lo > 0.0 && fpiv_to_iv(zvr_fp).lo > 0.0, "positive z mins");
        REQ(fpiv_to_iv(z05_fp).hi < half_L.lo && fpiv_to_iv(zvr_fp).hi < half_L.lo && iv_sub(z0, r).lo > 0.0, "z mins < L0/2");

        Iv phi_05 = phi_iv(x_fp, z05_fp);
        Iv phi_s1 = phi_iv(x_fp, zs1_fp);
        Iv phi_s2 = phi_iv(x_fp, zs2_fp);
        Iv phi_lift = phi_iv(x_fp, zlf_fp);
        Iv phi_var = phi_iv(x_fp, zvr_fp);
        REQ(phi_05.lo > 0.0 && phi_s1.lo > 0.0 && phi_s2.lo > 0.0 && phi_lift.lo > 0.0 && phi_var.lo > 0.0, "positive phi mins");

        Iv d05_num = iv_add(e, iv_div(delta, phi_05));
        Iv ds1_num = iv_add(e, iv_div(delta, phi_s1));
        Iv inner_num = iv_add(e, iv_div(delta, phi_s2));
        Iv lift_num = iv_add(e, iv_div(delta, phi_lift));

        Iv one_m_Br2 = iv_sub(iv_exact(1.0), iv_mul(B, r2));
        Iv two_m = iv_mul(iv_exact(2.0), m);
        Iv x2_half = iv_div(iv_sq(x), iv_exact(2.0));
        Iv one_m_half_b = iv_sub(iv_exact(1.0), iv_div(b, iv_exact(2.0)));
        Iv denom_csq = iv_sub(inv_b, iv_sq(p[1]));
        Iv one_m_u = iv_sub(iv_exact(1.0), u);
        Iv u2 = iv_sq(u);
        double case_worst = 1e9;

        for (int64_t idx = cs->g_lo_idx; idx < cs->g_hi_idx; ++idx) {
            Iv g_lo = iv_rat(idx, cs->g_den);
            Iv g_hi = iv_rat(idx + 1, cs->g_den);
            Iv a_star = iv_max(a_floor, iv_sub(u, g_hi));
            Iv excess = iv_div(g_hi, one_m_Br2);
            Iv mult = iv_div(iv_min(iv_rat(1052, 1000), iv_add(iv_exact(1.0), iv_div(excess, iv_mul(iv_exact(2.0), a_star)))), a_star);
            double band_margin_lo = 1e9;

            if (a_star.lo >= a_dbl.hi || (a_star.hi >= a_dbl.lo && !cs->allow_middle_ord)) {
                REQ(a_star.lo >= a_dbl.hi - 1e-14, "doubled threshold");
                Iv lam = iv_mul(iv_exact(4.0), iv_mul(B, r2));
                REQ(iv_mul(r2, iv_add(iv_exact(1.0), iv_div(excess, a_star))).hi < iv_sq(R_max).lo, "R_dbl <= R_max");
                REQ(iv_mul(d05_num, mult).hi <= iv_mul(a_star, P1_min).lo, "step-1 s1 check");
                REQ(iv_mul(ds1_num, mult).hi <= iv_mul(a_star, P2_min).lo, "step-2 s2 check");

                Iv guard = iv_add(line_ic[0], iv_mul(line_sl[0], a_star));
                for (int di = 1; di < cs->n_duals; ++di) {
                    Iv g2 = iv_add(line_ic[di], iv_mul(line_sl[di], a_star));
                    if (g2.lo > guard.lo) guard = g2;
                }
                REQ(guard.lo > 0.0, "guard > 0");

                int n_sub = (cs->beta.num > 0) ? 2 : 1;
                for (int sub = 0; sub < n_sub; ++sub) {
                    Iv d_ann_frac = (sub == 0) ? iv_exact(1.0) : iv_sub(iv_exact(1.0), tau);
                    Iv beta_val = (sub == 0) ? beta : iv_exact(0.0);
                    Iv phi_opp_cap = (sub == 0) ? iv_mul(tau, delta) : iv_exact(0.0);

                    Iv q_lo = iv_sub(a_star, iv_div(iv_mul(d_ann_frac, delta), iv_mul(iv_exact(2.0), guard)));
                    REQ(q_lo.lo > 0.0 && q_lo.hi < two_m.lo && excess.hi < q_lo.lo, "primary mass q_lo");
                    Iv scale_q = iv_add(iv_exact(1.0), iv_div(excess, q_lo));
                    REQ(iv_mul(r2, scale_q).hi < iv_sq(R_max).lo, "primary window R <= R_max");

                    Iv cap = iv_max(iv_mul(inner_num, mult), iv_div(iv_mul(lift_num, iv_mul(scale_q, iv_sqrt(scale_q))), q_lo));
                    REQ(cap.hi < a_star.lo, "cap < a_star");

                    Iv var_phi = iv_mul(x2_half, iv_div(iv_mul(r2, excess), q_lo));
                    Iv gamma0 = iv_div(iv_sq(iv_div(q_lo, two_m)), iv_exact(3.0));
                    Iv k_var = iv_mul(iv_sub(iv_exact(1.0), eta_v), iv_mul(c_curv, gamma0));
                    Iv c_err = iv_div(iv_mul(iv_sq(x), iv_mul(q_lo, delta)),
                                      iv_mul(iv_exact(8.0), iv_mul(iv_sq(m), phi_var)));
                    Iv eps_phi = iv_div(iv_sq(c_err), iv_mul(iv_exact(4.0), iv_mul(eta_v, iv_mul(c_curv, gamma0))));
                    REQ(iv_div(iv_mul(p_tilde_max, q_lo), two_m).hi < R_test_cap.lo, "test radius < R_test_cap");
                    REQ(iv_sub(iv_sub(iv_mul(k_var, iv_sq(p_tilde_max)), var_phi), eps_phi).lo > b.hi, "large arc");

                    Iv inv_b_eff = iv_add(inv_b, beta_val);
                    Iv alpha_eff = iv_mul(one_m_half_b, iv_mul(inv_b_eff, k_var));
                    Iv H_star = iv_add(iv_exact(1.0), iv_mul(one_m_half_b, iv_mul(inv_b_eff, iv_mul(iv_exact(2.0), iv_add(var_phi, eps_phi)))));
                    Iv extra = iv_add(iv_div(iv_sq(H_star), iv_mul(iv_exact(2.0), alpha_eff)), iv_mul(beta_val, phi_opp_cap));

                    Iv c_sq = iv_div(iv_sq(iv_mul(iv_sub(u, iv_div(cap, iv_exact(2.0))), p[1])), denom_csq);
                    Iv margin = iv_sub(iv_sub(iv_add(iv_sub(iv_sub(J, u2), c_sq), iv_mul(iv_mul(iv_sub(iv_exact(1.0), lam), u), g_lo)),
                                              iv_mul(one_m_u, cap)), extra);
                    REQ(margin.lo > 0.0, "nonpositive doubled margin");
                    if (margin.lo < band_margin_lo) band_margin_lo = margin.lo;
                }
            } else {
                REQ(cs->allow_middle_ord, "unexpected low a_star");
                Iv lam = (a_star.lo >= a_mid.hi) ? iv_mul(iv_exact(4.0), iv_mul(B, r2)) : iv_div(B, beta_ord);
                Iv cap = iv_mul(iv_add(iv_mul(iv_exact(2.0), e), iv_mul(iv_exact(2.0), delta)), mult);
                REQ(cap.hi < a_star.lo, "cap < a_star (mid/ord)");
                Iv c_sq = iv_div(iv_sq(iv_mul(iv_sub(u, iv_div(cap, iv_exact(2.0))), p[1])), denom_csq);
                Iv margin = iv_sub(iv_add(iv_sub(iv_sub(J, u2), c_sq), iv_mul(iv_mul(iv_sub(iv_exact(1.0), lam), u), g_lo)),
                                   iv_mul(one_m_u, cap));
                REQ(margin.lo > 0.0, "nonpositive mid/ord margin");
                band_margin_lo = margin.lo;
            }
            if (band_margin_lo < case_worst) case_worst = band_margin_lo;
            if (band_margin_lo < rep->worst_margin) rep->worst_margin = band_margin_lo;
            rep->total_bands++;
        }
        if (verbose) {
            printf("  %s (r=%lld/%lld): bands=%lld, min_margin_lo=%.6e\n",
                   cs->name, (long long)cs->r.num, (long long)cs->r.den,
                   (long long)(cs->g_hi_idx - cs->g_lo_idx), case_worst);
        }
    }

    rep->ok = 1;
    if (verbose) {
        printf("C99 INDEPENDENT VERIFICATION PASSED: C_1c <= %lld/%lld = %.8f\n",
               (long long)cert->m.num, (long long)cert->m.den, (double)cert->m.num / (double)cert->m.den);
        printf("  total_bands=%d, clenshaw_curvature_cells=%d, global_min_margin_lo=%.6e\n",
               rep->total_bands, rep->total_clenshaw_cells, rep->worst_margin);
    }
    return 1;
}

static int run_negative_controls(const Cert *base) {
    int passed = 0;
    const int total = 10;
    for (int nc = 1; nc <= total; ++nc) {
        Cert bad = *base;
        const char *name = "";
        switch (nc) {
            case 1: name = "NC1_too_low_m"; bad.m.num -= 50; break;
            case 2: name = "NC2_bad_kernel_w"; bad.kernel_w[0] += 5000; break;
            case 3: name = "NC3_bad_dual_intercept"; bad.cases[0].duals[0].coeffs[0] += 1000000LL; break;
            case 4: name = "NC4_nonmonotone_radii"; bad.cases[1].r = bad.cases[0].r; break;
            case 5: name = "NC5_bad_z_cut_separation"; bad.cases[0].z_cut.num = 390; bad.cases[0].z_cut.den = 1000; break;
            case 6: name = "NC6_bad_case_gap"; bad.cases[1].g_lo_idx += 100; break;
            case 7: name = "NC7_bad_t_cut"; bad.cases[0].t_cut.num -= 500; break;
            case 8: name = "NC8_negative_dual_slope"; bad.cases[0].duals[0].coeffs[bad.dual_deg + 1] = -1; break;
            case 9: name = "NC9_invalid_pythagorean_triple"; bad.cases[0].duals[0].pyth[0][0] += 1; break;
            case 10: name = "NC10_false_P2_min_bound"; bad.P2_min.num = 900; break;
        }
        VerifyReport r;
        int ok = verify_cert(&bad, 0, &r);
        if (!ok) {
            passed++;
            printf("  [PASS] %s: rejected (%s)\n", name, r.err);
        } else {
            printf("  [FAIL] %s: UNEXPECTEDLY ACCEPTED!\n", name);
        }
    }
    printf("Negative controls: %d/%d rejected as expected.\n", passed, total);
    return (passed == total);
}

int main(int argc, char **argv) {
    const char *cert_path = NULL;
    int do_nc = 0;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--neg-controls") == 0) do_nc = 1;
        else if (strcmp(argv[i], "--cert") == 0 && i + 1 < argc) cert_path = argv[++i];
        else if (argv[i][0] != '-') cert_path = argv[i];
    }
    if (!cert_path) {
        fprintf(stderr, "Usage: %s [--cert] <cert_1c.json> [--neg-controls]\n", argv[0]);
        return 2;
    }

    FILE *fp = fopen(cert_path, "rb");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", cert_path); return 2; }
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(fp); return 2; }
    size_t nread = fread(buf, 1, (size_t)sz, fp);
    fclose(fp);
    buf[nread] = '\0';

    Cert cert;
    if (!parse_cert_json(buf, nread, &cert)) {
        fprintf(stderr, "JSON parse error in %s\n", cert_path);
        free(buf);
        return 1;
    }
    free(buf);

    G_PI = fpiv_pi();
    G_TWO_PI = fpiv_mul_u32(G_PI, 2u);

    VerifyReport rep;
    if (!verify_cert(&cert, 1, &rep)) {
        fprintf(stderr, "VERIFICATION FAILED: %s\n", rep.err);
        return 1;
    }
    if (do_nc) {
        printf("\nRunning 10 planted-error negative controls (C99):\n");
        if (!run_negative_controls(&cert)) return 1;
    }
    return 0;
}
