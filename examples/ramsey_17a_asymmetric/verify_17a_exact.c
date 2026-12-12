/*
 * Standalone Zero-Float C11 Exact Verifier for Constant 17a
 * (Diagonal Ramsey Upper Bound via Asymmetric Higher-Moment Book Potential |X| |Y|^{Theta(lambda)})
 *
 * Compile: cc -O2 -Wall -Wextra -Werror -std=c11 -o verify_17a_exact verify_17a_exact.c
 * Run:     ./verify_17a_exact cert_17a_asym.json
 *
 * Guarantees:
 *   - ZERO external libraries (POSIX/C11 libc only; NO -lm, NO math.h!).
 *   - ZERO floating-point types (no double, no float anywhere in the program!).
 *   - Exact signed __int128 outward-rounded fixed-point interval arithmetic at scale 2^80
 *     with exact 256-bit schoolbook multiplication and exact 208-by-128 bit restoring division.
 *   - Proved alternating-Taylor exp(-x), positive-Taylor exp(+x), and 16-table atanh ln(x).
 *   - Independently verifies GNNW2024 v2 baseline F_{0.03}, Track A (5 stages), Track B (5 stages),
 *     [WMR2026] & [Gri26] refutations, and 10 in-memory adversarial tamper controls.
 */

#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

#define FB_BITS 80
#define FB_ONE  ((i128)1 << FB_BITS)
#define FB_HALF ((i128)1 << (FB_BITS - 1))
#define FB_QTR  ((i128)1 << (FB_BITS - 2))
#define FB_MASK (((u128)1 << FB_BITS) - 1)
#define FB_MAX_MAG ((u128)1 << 125)

static void die_msg(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(2);
}

/* ============================================================
 * 1. Exact 256-bit Fixed-Point Helpers & Outward-Rounded IBall
 * ============================================================ */

typedef struct {
    i128 lo;
    i128 hi;
} IBall;

typedef struct {
    i128 num;
    i128 den;
} ExactRat;

static inline u128 i128_abs_u128(i128 x) {
    if (x >= 0) return (u128)x;
    return (u128)(-(x + 1)) + 1;
}

/* Exact floor((num * 2^80) / den) for u128 num, u128 den > 0; sets *rem_nz = (remainder != 0). */
static u128 udiv_scaled(u128 num, u128 den, int *rem_nz) {
    if (den == 0) die_msg("udiv_scaled: division by zero");
    u128 q = num / den;
    u128 r = num % den;
    if (q >= ((u128)1 << 45)) die_msg("udiv_scaled: integer part overflow");
    for (int i = 0; i < FB_BITS; i++) {
        int carry = (int)(r >> 127);
        r <<= 1;
        q <<= 1;
        if (carry || r >= den) {
            r -= den;
            q |= 1;
        }
    }
    if (q > FB_MAX_MAG) die_msg("udiv_scaled: result overflow");
    *rem_nz = (r != 0);
    return q;
}

/* Exact signed multiplication (a * b) / 2^80, returning floor in *out_lo and ceil in *out_hi. */
static void smul_scaled(i128 a, i128 b, i128 *out_lo, i128 *out_hi) {
    if (a == 0 || b == 0) {
        *out_lo = 0;
        *out_hi = 0;
        return;
    }
    int neg = (a < 0) ^ (b < 0);
    u128 ua = i128_abs_u128(a);
    u128 ub = i128_abs_u128(b);

    uint64_t al = (uint64_t)ua;
    uint64_t ah = (uint64_t)(ua >> 64);
    uint64_t bl = (uint64_t)ub;
    uint64_t bh = (uint64_t)(ub >> 64);

    u128 p0 = (u128)al * bl;
    u128 p1 = (u128)al * bh;
    u128 p2 = (u128)ah * bl;
    u128 p3 = (u128)ah * bh;

    u128 mid = (p0 >> 64) + (p1 & UINT64_MAX) + (p2 & UINT64_MAX);
    u128 lo128 = (p0 & UINT64_MAX) | (mid << 64);
    u128 hi128 = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);

    /* Shift right by 80: mag = (hi128 << 48) | (lo128 >> 80) */
    if ((hi128 >> 77) != 0) die_msg("smul_scaled: product overflow");
    u128 mag = (hi128 << (128 - FB_BITS)) | (lo128 >> FB_BITS);
    if (mag > FB_MAX_MAG) die_msg("smul_scaled: magnitude overflow");
    int rem = ((lo128 & FB_MASK) != 0);

    if (!neg) {
        *out_lo = (i128)mag;
        *out_hi = (i128)(mag + (u128)rem);
    } else {
        *out_lo = -(i128)(mag + (u128)rem);
        *out_hi = -(i128)mag;
    }
}

static IBall ib_rat(i128 num, i128 den) {
    if (den == 0) die_msg("ib_rat: zero denominator");
    if (den < 0) { num = -num; den = -den; }
    int neg = (num < 0);
    u128 un = i128_abs_u128(num);
    u128 ud = (u128)den;
    int rem = 0;
    u128 q = udiv_scaled(un, ud, &rem);
    if (!neg) return (IBall){(i128)q, (i128)(q + (u128)rem)};
    return (IBall){-(i128)(q + (u128)rem), -(i128)q};
}

static inline IBall ib_from_exact(ExactRat r) {
    return ib_rat(r.num, r.den);
}

static inline IBall ib_add(IBall a, IBall b) {
    return (IBall){a.lo + b.lo, a.hi + b.hi};
}

static inline IBall ib_sub(IBall a, IBall b) {
    return (IBall){a.lo - b.hi, a.hi - b.lo};
}

static inline IBall ib_neg(IBall a) {
    return (IBall){-a.hi, -a.lo};
}

static inline IBall ib_mul_int(IBall a, int64_t n) {
    if (n >= 0) return (IBall){a.lo * n, a.hi * n};
    return (IBall){a.hi * n, a.lo * n};
}

static IBall ib_div_int(IBall a, int64_t n) {
    if (n == 0) die_msg("ib_div_int: div by 0");
    if (n < 0) { a = ib_neg(a); n = -n; }
    i128 d = (i128)n;
    /* Floor(a.lo / d) and Ceil(a.hi / d) for d > 0 */
    i128 qlo = a.lo / d;
    i128 rlo = a.lo % d;
    if (rlo < 0) qlo -= 1;
    i128 qhi = a.hi / d;
    i128 rhi = a.hi % d;
    if (rhi > 0) qhi += 1;
    return (IBall){qlo, qhi};
}

static IBall ib_mul(IBall a, IBall b) {
    i128 l1, h1, l2, h2, l3, h3, l4, h4;
    smul_scaled(a.lo, b.lo, &l1, &h1);
    smul_scaled(a.lo, b.hi, &l2, &h2);
    smul_scaled(a.hi, b.lo, &l3, &h3);
    smul_scaled(a.hi, b.hi, &l4, &h4);
    i128 lo = l1;
    if (l2 < lo) lo = l2;
    if (l3 < lo) lo = l3;
    if (l4 < lo) lo = l4;
    i128 hi = h1;
    if (h2 > hi) hi = h2;
    if (h3 > hi) hi = h3;
    if (h4 > hi) hi = h4;
    return (IBall){lo, hi};
}

static IBall ib_sqr(IBall a) {
    i128 lo, hi, tmp;
    if (a.lo >= 0) {
        smul_scaled(a.lo, a.lo, &lo, &tmp);
        smul_scaled(a.hi, a.hi, &tmp, &hi);
        return (IBall){lo, hi};
    }
    if (a.hi <= 0) {
        smul_scaled(a.hi, a.hi, &lo, &tmp);
        smul_scaled(a.lo, a.lo, &tmp, &hi);
        return (IBall){lo, hi};
    }
    i128 m = (-a.lo > a.hi) ? -a.lo : a.hi;
    smul_scaled(m, m, &tmp, &hi);
    return (IBall){0, hi};
}

static IBall ib_div(IBall a, IBall b) {
    if (b.lo <= 0 && b.hi >= 0) die_msg("ib_div: denominator contains zero");
    if (b.hi < 0) {
        a = ib_neg(a);
        b = ib_neg(b);
    }
    /* Now 0 < b.lo <= b.hi */
    int rem = 0;
    i128 qlo, qhi;
    if (a.lo >= 0) {
        u128 q = udiv_scaled((u128)a.lo, (u128)b.hi, &rem);
        qlo = (i128)q;
    } else {
        u128 q = udiv_scaled(i128_abs_u128(a.lo), (u128)b.lo, &rem);
        qlo = -(i128)(q + (u128)rem);
    }
    if (a.hi >= 0) {
        u128 q = udiv_scaled((u128)a.hi, (u128)b.lo, &rem);
        qhi = (i128)(q + (u128)rem);
    } else {
        u128 q = udiv_scaled(i128_abs_u128(a.hi), (u128)b.hi, &rem);
        qhi = -(i128)q;
    }
    return (IBall){qlo, qhi};
}

static inline IBall ib_abs_ub(IBall a) {
    i128 m = (a.hi >= -a.lo) ? a.hi : -a.lo;
    return (IBall){m, m};
}

static void format_fixed_one(i128 x, int round_up, int digits, char *out, size_t sz) {
    int neg = (x < 0);
    u128 ux = i128_abs_u128(x);
    u128 ip = ux >> FB_BITS;
    u128 fp = ux & FB_MASK;
    char fbuf[32];
    if (digits > 24) digits = 24;
    for (int i = 0; i < digits; i++) {
        fp *= 10;
        fbuf[i] = (char)('0' + (int)(fp >> FB_BITS));
        fp &= FB_MASK;
    }
    fbuf[digits] = '\0';
    int bump = 0;
    if (fp != 0) {
        if (!neg && round_up) bump = 1;
        if (neg && !round_up) bump = 1;
    }
    if (bump) {
        for (int i = digits - 1; i >= 0; i--) {
            if (fbuf[i] < '9') { fbuf[i]++; bump = 0; break; }
            fbuf[i] = '0';
        }
        if (bump) ip += 1;
    }
    snprintf(out, sz, "%s%llu.%s", (neg ? "-" : ""), (unsigned long long)ip, fbuf);
}

static void ib_format_dec(IBall a, int digits, char *buf, size_t sz) {
    char s1[48], s2[48];
    format_fixed_one(a.lo, 0, digits, s1, sizeof(s1));
    format_fixed_one(a.hi, 1, digits, s2, sizeof(s2));
    snprintf(buf, sz, "[%s, %s]", s1, s2);
}

/* ============================================================
 * 2. Proved Transcendentals: exp_neg, exp_pos, ln (16-table)
 * ============================================================ */

static IBall exp_neg_scalar(i128 x) {
    if (x < 0) die_msg("exp_neg_scalar: x < 0");
    if (x == 0) return (IBall){FB_ONE, FB_ONE};
    if (x > ((i128)60 << FB_BITS)) return (IBall){0, 1}; /* e^-60 < 2^-86 < 2^-80 */
    int k = 0;
    while ((x >> k) >= FB_QTR) k++;
    i128 u_lo = x >> k;
    i128 u_hi = u_lo + ((k > 0 && (x & (((i128)1 << k) - 1)) != 0) ? 1 : 0);

    i128 t_lo = FB_ONE, t_hi = FB_ONE;
    i128 s_lo = FB_ONE, s_hi = FB_ONE;
    /* Alternating Taylor up to n=19 (odd) + t_20: (1/4)^20 / 20! < 4e-31 << 2^-80 */
    for (int n = 1; n <= 19; n++) {
        i128 p_lo, p_hi, tmp;
        smul_scaled(t_lo, u_lo, &p_lo, &tmp);
        smul_scaled(t_hi, u_hi, &tmp, &p_hi);
        IBall nt = ib_div_int((IBall){p_lo, p_hi}, n);
        t_lo = nt.lo; t_hi = nt.hi;
        if (n & 1) { s_lo -= t_hi; s_hi -= t_lo; }
        else       { s_lo += t_lo; s_hi += t_hi; }
    }
    i128 tmp, p20_hi;
    smul_scaled(t_hi, u_hi, &tmp, &p20_hi);
    i128 t20_hi = ib_div_int((IBall){0, p20_hi}, 20).hi;
    i128 lo = (s_lo > 0) ? s_lo : 0;
    i128 hi = s_hi + t20_hi;
    if (hi > FB_ONE) hi = FB_ONE;

    for (int i = 0; i < k; i++) {
        smul_scaled(lo, lo, &lo, &tmp);
        smul_scaled(hi, hi, &tmp, &hi);
    }
    if (hi > FB_ONE) hi = FB_ONE;
    return (IBall){lo, hi};
}

static IBall exp_pos_scalar(i128 x) {
    if (x < 0) die_msg("exp_pos_scalar: x < 0");
    if (x == 0) return (IBall){FB_ONE, FB_ONE};
    int k = 0;
    while ((x >> k) >= FB_QTR) k++;
    i128 u_lo = x >> k;
    i128 u_hi = u_lo + ((k > 0 && (x & (((i128)1 << k) - 1)) != 0) ? 1 : 0);

    i128 t_lo = FB_ONE, t_hi = FB_ONE;
    i128 s_lo = FB_ONE, s_hi = FB_ONE;
    /* Positive Taylor up to n=20; remainder <= (u^21/21!)/(1-1/88) < t_20 / 80 */
    for (int n = 1; n <= 20; n++) {
        i128 p_lo, p_hi, tmp;
        smul_scaled(t_lo, u_lo, &p_lo, &tmp);
        smul_scaled(t_hi, u_hi, &tmp, &p_hi);
        IBall nt = ib_div_int((IBall){p_lo, p_hi}, n);
        t_lo = nt.lo; t_hi = nt.hi;
        s_lo += t_lo;
        s_hi += t_hi;
    }
    i128 rem = (t_hi / 80) + 2;
    i128 lo = s_lo, hi = s_hi + rem, tmp;
    for (int i = 0; i < k; i++) {
        smul_scaled(lo, lo, &lo, &tmp);
        smul_scaled(hi, hi, &tmp, &hi);
    }
    return (IBall){lo, hi};
}

static inline IBall exp_scalar(i128 x) {
    return (x >= 0) ? exp_pos_scalar(x) : exp_neg_scalar(-x);
}

static inline IBall ib_exp(IBall x) {
    return (IBall){exp_scalar(x.lo).lo, exp_scalar(x.hi).hi};
}

static inline IBall ib_exp_neg(IBall x) {
    if (x.lo < 0) return ib_exp(ib_neg(x));
    return (IBall){exp_neg_scalar(x.hi).lo, exp_neg_scalar(x.lo).hi};
}

static IBall two_atanh_ball(IBall z, int terms) {
    if (ib_abs_ub(z).hi > FB_HALF) die_msg("two_atanh_ball: |z| > 1/2");
    IBall z2 = ib_sqr(z);
    IBall zpow = z;
    IBall acc = z;
    for (int j = 1; j < terms; j++) {
        zpow = ib_mul(zpow, z2);
        acc = ib_add(acc, ib_div_int(zpow, 2 * j + 1));
    }
    i128 znext = ib_abs_ub(ib_mul(zpow, z2)).hi;
    i128 rem = (8 * znext) / (3 * (2 * terms + 1)) + 2;
    return (IBall){(acc.lo << 1) - rem, (acc.hi << 1) + rem};
}

static IBall LN_TABLE[33];
static IBall LN2;

static void init_ln_table(void) {
    LN_TABLE[16] = (IBall){0, 0};
    for (int k = 17; k <= 32; k++) {
        IBall z = ib_rat(k - 16, k + 16);
        /* |z| <= 1/3 -> (1/3)^65 < 3e-31 << 2^-80 */
        LN_TABLE[k] = two_atanh_ball(z, 32);
    }
    LN2 = LN_TABLE[32];
}

static int u128_bitlen(u128 v) {
    uint64_t hi = (uint64_t)(v >> 64);
    if (hi != 0) return 128 - __builtin_clzll(hi);
    uint64_t lo = (uint64_t)v;
    if (lo != 0) return 64 - __builtin_clzll(lo);
    return 0;
}

static IBall ln_scalar(i128 x) {
    if (x <= 0) die_msg("ln_scalar: x <= 0");
    int e = u128_bitlen((u128)x) - 1 - FB_BITS;
    i128 m_lo, m_hi;
    if (e >= 0) {
        m_lo = x >> e;
        m_hi = m_lo + ((e > 0 && (x & (((i128)1 << e) - 1)) != 0) ? 1 : 0);
    } else {
        m_lo = x << (-e);
        m_hi = m_lo;
    }
    int k = (int)((m_lo * 16 + FB_HALF) >> FB_BITS);
    if (k < 16) k = 16;
    if (k > 32) k = 32;
    /* r = 16 * m / k */
    IBall r = ib_div_int((IBall){m_lo * 16, m_hi * 16}, k);
    IBall one = {FB_ONE, FB_ONE};
    IBall z = ib_div(ib_sub(r, one), ib_add(r, one));
    /* |z| < 1/58 -> 10 terms gives (1/58)^21 < 10^-37 << 2^-80 */
    IBall res = ib_add(ib_mul_int(LN2, e), LN_TABLE[k]);
    return ib_add(res, two_atanh_ball(z, 10));
}

static inline IBall ib_ln(IBall x) {
    if (x.lo <= 0) die_msg("ib_ln: non-positive interval");
    if (x.lo == x.hi) return ln_scalar(x.lo);
    return (IBall){ln_scalar(x.lo).lo, ln_scalar(x.hi).hi};
}

/* ============================================================
 * 3. Exact Decimal / Rational Parsing & Comparison
 * ============================================================ */

static ExactRat parse_exact_rat(const char *s) {
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    else if (*s == '+') s++;
    /* Check if rational "num/den" */
    const char *slash = strchr(s, '/');
    if (slash) {
        i128 num = 0, den = 0;
        for (const char *p = s; p < slash; p++) {
            if (!isdigit((unsigned char)*p)) die_msg("parse_exact_rat: bad num");
            num = num * 10 + (*p - '0');
        }
        for (const char *p = slash + 1; *p; p++) {
            if (!isdigit((unsigned char)*p)) die_msg("parse_exact_rat: bad den");
            den = den * 10 + (*p - '0');
        }
        if (den <= 0) die_msg("parse_exact_rat: den <= 0");
        return (ExactRat){neg ? -num : num, den};
    }
    i128 num = 0, den = 1;
    int seen_dot = 0;
    for (const char *p = s; *p; p++) {
        if (*p == '.') {
            if (seen_dot) die_msg("parse_exact_rat: double dot");
            seen_dot = 1;
        } else if (isdigit((unsigned char)*p)) {
            num = num * 10 + (*p - '0');
            if (seen_dot) den *= 10;
        } else {
            die_msg("parse_exact_rat: unexpected char");
        }
    }
    return (ExactRat){neg ? -num : num, den};
}

static inline int rat_eq(ExactRat a, ExactRat b) { return a.num * b.den == b.num * a.den; }
static inline int rat_lt(ExactRat a, ExactRat b) { return a.num * b.den < b.num * a.den; }
static inline int rat_le(ExactRat a, ExactRat b) { return a.num * b.den <= b.num * a.den; }

/* ============================================================
 * 4. Minimal Zero-Dependency JSON Parser for cert_17a_asym.json
 * ============================================================ */

#define MAX_BUMPS 16

typedef struct {
    int stage;
    ExactRat lam0, mu0;
    ExactRat p_r[5], c_r[7], r_r[MAX_BUMPS];
    int alphas[7];
    int num_bumps;
    ExactRat bump_c[MAX_BUMPS], bump_w[MAX_BUMPS];
    ExactRat tail_theta0, tail_cM, tail_gY;
    int has_const_theta;
    ExactRat const_theta;
    int num_cells;
    ExactRat *nodes;       /* num_cells + 1 */
    ExactRat *M_nodes;     /* num_cells + 1 */
    ExactRat *theta_nodes; /* num_cells + 1 or NULL */
    ExactRat *alpha_cells; /* num_cells */
    ExactRat *beta_cells;  /* num_cells */
    ExactRat *mA1_cells;   /* num_cells */
    ExactRat *mB1_cells;   /* num_cells */
    ExactRat *mA2_cells;   /* num_cells */
    ExactRat *mB2_cells;   /* num_cells */
} StageData;

typedef struct {
    ExactRat claimed_bound;
    ExactRat tight_bound;
    int num_stages;
    StageData stages[8];
} TrackData;

typedef struct {
    const char *p;
} JCur;

static void j_ws(JCur *c) { while (*c->p && isspace((unsigned char)*c->p)) c->p++; }
static void j_expect(JCur *c, char ch) { j_ws(c); if (*c->p != ch) die_msg("JSON syntax error"); c->p++; }

static void j_read_str(JCur *c, char *out, size_t maxsz) {
    j_expect(c, '"');
    size_t i = 0;
    while (*c->p && *c->p != '"') {
        if (*c->p == '\\') c->p++;
        if (i + 1 < maxsz) out[i++] = *c->p;
        c->p++;
    }
    out[i] = '\0';
    if (*c->p != '"') die_msg("JSON unterminated string");
    c->p++;
}

static int j_read_int(JCur *c) {
    j_ws(c);
    int neg = 0;
    if (*c->p == '-') { neg = 1; c->p++; }
    int v = 0;
    while (isdigit((unsigned char)*c->p)) { v = v * 10 + (*c->p - '0'); c->p++; }
    return neg ? -v : v;
}

static void j_skip_val(JCur *c) {
    j_ws(c);
    if (*c->p == '"') {
        char tmp[64];
        j_read_str(c, tmp, sizeof(tmp));
    } else if (*c->p == '{') {
        c->p++; j_ws(c);
        if (*c->p == '}') { c->p++; return; }
        for (;;) {
            char k[64];
            j_read_str(c, k, sizeof(k));
            j_expect(c, ':');
            j_skip_val(c);
            j_ws(c);
            if (*c->p == ',') { c->p++; continue; }
            j_expect(c, '}');
            return;
        }
    } else if (*c->p == '[') {
        c->p++; j_ws(c);
        if (*c->p == ']') { c->p++; return; }
        for (;;) {
            j_skip_val(c);
            j_ws(c);
            if (*c->p == ',') { c->p++; continue; }
            j_expect(c, ']');
            return;
        }
    } else {
        while (*c->p && *c->p != ',' && *c->p != '}' && *c->p != ']' && !isspace((unsigned char)*c->p)) c->p++;
    }
}

static ExactRat *j_read_rat_array(JCur *c, int *out_len) {
    j_ws(c);
    if (strncmp(c->p, "null", 4) == 0) {
        c->p += 4;
        *out_len = 0;
        return NULL;
    }
    j_expect(c, '[');
    int cap = 256, n = 0;
    ExactRat *arr = (ExactRat *)malloc((size_t)cap * sizeof(ExactRat));
    if (!arr) die_msg("OOM");
    j_ws(c);
    if (*c->p == ']') { c->p++; *out_len = 0; return arr; }
    for (;;) {
        char buf[64];
        j_read_str(c, buf, sizeof(buf));
        if (n >= cap) {
            cap *= 2;
            arr = (ExactRat *)realloc(arr, (size_t)cap * sizeof(ExactRat));
            if (!arr) die_msg("OOM");
        }
        arr[n++] = parse_exact_rat(buf);
        j_ws(c);
        if (*c->p == ',') { c->p++; continue; }
        j_expect(c, ']');
        break;
    }
    *out_len = n;
    return arr;
}

static void j_read_stage(JCur *c, StageData *st) {
    memset(st, 0, sizeof(*st));
    j_expect(c, '{');
    for (;;) {
        char key[64], val[128];
        j_read_str(c, key, sizeof(key));
        j_expect(c, ':');
        j_ws(c);
        if (strcmp(key, "stage") == 0) {
            st->stage = j_read_int(c);
        } else if (strcmp(key, "num_cells") == 0) {
            st->num_cells = j_read_int(c);
        } else if (strcmp(key, "lam0") == 0) {
            j_read_str(c, val, sizeof(val)); st->lam0 = parse_exact_rat(val);
        } else if (strcmp(key, "mu0") == 0) {
            j_read_str(c, val, sizeof(val)); st->mu0 = parse_exact_rat(val);
        } else if (strcmp(key, "const_theta") == 0) {
            if (strncmp(c->p, "null", 4) == 0) { c->p += 4; st->has_const_theta = 0; }
            else { j_read_str(c, val, sizeof(val)); st->has_const_theta = 1; st->const_theta = parse_exact_rat(val); }
        } else if (strcmp(key, "p_coeffs") == 0) {
            int n = 0; ExactRat *a = j_read_rat_array(c, &n);
            if (n != 5) die_msg("p_coeffs len != 5");
            memcpy(st->p_r, a, 5 * sizeof(ExactRat)); free(a);
        } else if (strcmp(key, "c_coeffs") == 0) {
            int n = 0; ExactRat *a = j_read_rat_array(c, &n);
            if (n != 7) die_msg("c_coeffs len != 7");
            memcpy(st->c_r, a, 7 * sizeof(ExactRat)); free(a);
        } else if (strcmp(key, "r_coeffs") == 0) {
            int n = 0; ExactRat *a = j_read_rat_array(c, &n);
            if (n < 1 || n > MAX_BUMPS) die_msg("r_coeffs len out of range");
            st->num_bumps = n;
            memcpy(st->r_r, a, (size_t)n * sizeof(ExactRat)); free(a);
        } else if (strcmp(key, "alphas") == 0) {
            j_expect(c, '[');
            for (int i = 0; i < 7; i++) {
                st->alphas[i] = j_read_int(c);
                j_ws(c);
                if (i < 6) j_expect(c, ',');
            }
            j_expect(c, ']');
        } else if (strcmp(key, "bumps") == 0) {
            j_expect(c, '[');
            int nb = 0;
            for (;;) {
                if (nb >= MAX_BUMPS) die_msg("too many bumps");
                j_expect(c, '[');
                j_read_str(c, val, sizeof(val)); st->bump_c[nb] = parse_exact_rat(val);
                j_expect(c, ',');
                j_read_str(c, val, sizeof(val)); st->bump_w[nb] = parse_exact_rat(val);
                j_expect(c, ']');
                nb++;
                j_ws(c);
                if (*c->p == ',') { c->p++; continue; }
                j_expect(c, ']');
                break;
            }
            if (st->num_bumps > 0 && st->num_bumps != nb) die_msg("bumps len != r_coeffs len");
            st->num_bumps = nb;
        } else if (strcmp(key, "tail") == 0) {
            j_expect(c, '{');
            for (;;) {
                char tk[32];
                j_read_str(c, tk, sizeof(tk));
                j_expect(c, ':');
                j_read_str(c, val, sizeof(val));
                if (strcmp(tk, "theta0") == 0) st->tail_theta0 = parse_exact_rat(val);
                else if (strcmp(tk, "c_M") == 0) st->tail_cM = parse_exact_rat(val);
                else if (strcmp(tk, "gamma_Y") == 0) st->tail_gY = parse_exact_rat(val);
                j_ws(c);
                if (*c->p == ',') { c->p++; continue; }
                j_expect(c, '}');
                break;
            }
        } else if (strcmp(key, "nodes") == 0) { int n; st->nodes = j_read_rat_array(c, &n); }
        else if (strcmp(key, "M_nodes") == 0) { int n; st->M_nodes = j_read_rat_array(c, &n); }
        else if (strcmp(key, "theta_nodes") == 0) { int n; st->theta_nodes = j_read_rat_array(c, &n); }
        else if (strcmp(key, "alpha_cells") == 0) { int n; st->alpha_cells = j_read_rat_array(c, &n); }
        else if (strcmp(key, "beta_cells") == 0) { int n; st->beta_cells = j_read_rat_array(c, &n); }
        else if (strcmp(key, "mA1_cells") == 0) { int n; st->mA1_cells = j_read_rat_array(c, &n); }
        else if (strcmp(key, "mB1_cells") == 0) { int n; st->mB1_cells = j_read_rat_array(c, &n); }
        else if (strcmp(key, "mA2_cells") == 0) { int n; st->mA2_cells = j_read_rat_array(c, &n); }
        else if (strcmp(key, "mB2_cells") == 0) { int n; st->mB2_cells = j_read_rat_array(c, &n); }
        else {
            j_skip_val(c);
        }
        j_ws(c);
        if (*c->p == ',') { c->p++; continue; }
        j_expect(c, '}');
        break;
    }
}

static void j_read_track(JCur *c, TrackData *tr) {
    memset(tr, 0, sizeof(*tr));
    j_expect(c, '{');
    for (;;) {
        char key[64], val[128];
        j_read_str(c, key, sizeof(key));
        j_expect(c, ':');
        if (strcmp(key, "claimed_rational_bound") == 0) {
            j_read_str(c, val, sizeof(val)); tr->claimed_bound = parse_exact_rat(val);
        } else if (strcmp(key, "tight_rational_bound") == 0) {
            j_read_str(c, val, sizeof(val)); tr->tight_bound = parse_exact_rat(val);
        } else if (strcmp(key, "stages") == 0) {
            j_expect(c, '[');
            for (;;) {
                if (tr->num_stages >= 8) die_msg("Too many stages");
                j_read_stage(c, &tr->stages[tr->num_stages++]);
                j_ws(c);
                if (*c->p == ',') { c->p++; continue; }
                j_expect(c, ']');
                break;
            }
        } else {
            j_skip_val(c);
        }
        j_ws(c);
        if (*c->p == ',') { c->p++; continue; }
        j_expect(c, '}');
        break;
    }
}

/* ============================================================
 * 5. Exact Function Evaluators (F_{b} and SmoothStage)
 * ============================================================ */

typedef struct {
    int is_f03;
    /* For F03 (with parameter b = b_num / b_den): */
    IBall a1, a2, a3, c_pp0, c_pp1, c_pp2, c_pp3;
    /* For SmoothStage: */
    IBall p[5], c[7], r[MAX_BUMPS];
    int alphas[7];
    int num_bumps;
    IBall bc[MAX_BUMPS], bw[MAX_BUMPS], bcw[MAX_BUMPS], b_c2w2[MAX_BUMPS], b_6ccw[MAX_BUMPS], b_3cw2[MAX_BUMPS];
    ExactRat bump_c_r[MAX_BUMPS], bump_w_r[MAX_BUMPS];
    IBall gp0, s0, gpp0;
    /* Cached endpoints: */
    IBall F1, Fp1;
} RegFunc;

static IBall reg_F(const RegFunc *fn, IBall lam) {
    IBall one = {FB_ONE, FB_ONE};
    if (fn->is_f03) {
        IBall lp1 = ib_add(one, lam);
        IBall h = ib_sub(ib_mul(lp1, ib_ln(lp1)), ib_mul(lam, ib_ln(lam)));
        IBall l2 = ib_sqr(lam), l3 = ib_mul(l2, lam);
        IBall q = ib_add(ib_add(ib_mul(fn->a1, lam), ib_mul(fn->a2, l2)), ib_mul(fn->a3, l3));
        return ib_add(h, ib_mul(q, ib_exp_neg(lam)));
    }
    IBall res = ib_neg(ib_mul(lam, ib_ln(lam)));
    IBall lp = lam;
    for (int m = 0; m < 5; m++) {
        res = ib_add(res, ib_mul(fn->p[m], lp));
        lp = ib_mul(lp, lam);
    }
    for (int j = 0; j < 7; j++) {
        IBall e = ib_exp_neg(ib_mul_int(lam, fn->alphas[j]));
        res = ib_add(res, ib_mul(fn->c[j], ib_sub(one, e)));
    }
    IBall l3 = ib_mul(ib_sqr(lam), lam);
    for (int k = 0; k < fn->num_bumps; k++) {
        IBall d = ib_add(ib_sqr(ib_sub(lam, fn->bc[k])), ib_sqr(fn->bw[k]));
        res = ib_add(res, ib_mul(fn->r[k], ib_div(l3, d)));
    }
    return res;
}

static IBall reg_Fp(const RegFunc *fn, IBall lam) {
    IBall one = {FB_ONE, FB_ONE};
    if (fn->is_f03) {
        IBall lp1 = ib_add(one, lam);
        IBall hp = ib_ln(ib_div(lp1, lam));
        IBall l2 = ib_sqr(lam), l3 = ib_mul(l2, lam);
        IBall q = ib_add(ib_add(ib_mul(fn->a1, lam), ib_mul(fn->a2, l2)), ib_mul(fn->a3, l3));
        IBall qp = ib_add(ib_add(fn->a1, ib_mul(ib_mul_int(fn->a2, 2), lam)), ib_mul(ib_mul_int(fn->a3, 3), l2));
        return ib_add(hp, ib_mul(ib_sub(qp, q), ib_exp_neg(lam)));
    }
    IBall res = ib_sub(ib_neg(ib_ln(lam)), one);
    IBall lp = one;
    for (int m = 0; m < 5; m++) {
        res = ib_add(res, ib_mul(ib_mul_int(fn->p[m], m + 1), lp));
        lp = ib_mul(lp, lam);
    }
    for (int j = 0; j < 7; j++) {
        IBall e = ib_exp_neg(ib_mul_int(lam, fn->alphas[j]));
        res = ib_add(res, ib_mul(ib_mul_int(fn->c[j], fn->alphas[j]), e));
    }
    IBall l2 = ib_sqr(lam);
    for (int k = 0; k < fn->num_bumps; k++) {
        IBall d = ib_add(ib_sqr(ib_sub(lam, fn->bc[k])), ib_sqr(fn->bw[k]));
        IBall poly = ib_add(ib_sub(l2, ib_mul(ib_mul_int(fn->bc[k], 4), lam)), ib_mul_int(fn->bcw[k], 3));
        IBall num = ib_mul(l2, poly);
        res = ib_add(res, ib_mul(fn->r[k], ib_div(num, ib_sqr(d))));
    }
    return res;
}

static IBall reg_Fpp(const RegFunc *fn, IBall lam) {
    IBall one = {FB_ONE, FB_ONE};
    if (fn->is_f03) {
        IBall lp1 = ib_add(one, lam);
        IBall hpp = ib_neg(ib_div(one, ib_mul(lam, lp1)));
        IBall l2 = ib_sqr(lam), l3 = ib_mul(l2, lam);
        IBall poly = ib_add(ib_add(fn->c_pp0, ib_mul(fn->c_pp1, lam)),
                            ib_add(ib_mul(fn->c_pp2, l2), ib_mul(fn->c_pp3, l3)));
        return ib_add(hpp, ib_mul(poly, ib_exp_neg(lam)));
    }
    IBall res = ib_neg(ib_div(one, lam));
    IBall lp = one;
    for (int m = 1; m < 5; m++) {
        res = ib_add(res, ib_mul(ib_mul_int(fn->p[m], (m + 1) * m), lp));
        lp = ib_mul(lp, lam);
    }
    for (int j = 0; j < 7; j++) {
        IBall e = ib_exp_neg(ib_mul_int(lam, fn->alphas[j]));
        res = ib_sub(res, ib_mul(ib_mul_int(fn->c[j], fn->alphas[j] * fn->alphas[j]), e));
    }
    IBall l2 = ib_sqr(lam);
    for (int k = 0; k < fn->num_bumps; k++) {
        IBall d = ib_add(ib_sqr(ib_sub(lam, fn->bc[k])), ib_sqr(fn->bw[k]));
        IBall d3 = ib_mul(ib_sqr(d), d);
        IBall poly = ib_add(ib_sub(ib_mul(fn->b_c2w2[k], l2), ib_mul(fn->b_6ccw[k], lam)), fn->b_3cw2[k]);
        IBall num = ib_mul(ib_mul_int(lam, 2), poly);
        res = ib_add(res, ib_mul(fn->r[k], ib_div(num, d3)));
    }
    return res;
}

static void init_f03(RegFunc *fn, int64_t b_num, int64_t b_den) {
    memset(fn, 0, sizeof(*fn));
    fn->is_f03 = 1;
    fn->a1 = ib_rat(-1, 4);
    fn->a2 = ib_rat(b_num, b_den);
    fn->a3 = ib_rat(2, 25);
    /* c_pp0 = 1/2 + 2b, c_pp1 = 23/100 - 4b, c_pp2 = b - 12/25, c_pp3 = 2/25 */
    fn->c_pp0 = ib_rat(b_den + 4 * b_num, 2 * b_den);
    fn->c_pp1 = ib_rat(23 * b_den - 400 * b_num, 100 * b_den);
    fn->c_pp2 = ib_rat(25 * b_num - 12 * b_den, 25 * b_den);
    fn->c_pp3 = fn->a3;
    IBall one = {FB_ONE, FB_ONE};
    fn->F1 = reg_F(fn, one);
    fn->Fp1 = reg_Fp(fn, one);
}

static void init_smooth(RegFunc *fn, const StageData *st) {
    memset(fn, 0, sizeof(*fn));
    fn->is_f03 = 0;
    for (int m = 0; m < 5; m++) fn->p[m] = ib_from_exact(st->p_r[m]);
    for (int j = 0; j < 7; j++) {
        fn->c[j] = ib_from_exact(st->c_r[j]);
        fn->alphas[j] = st->alphas[j];
    }
    fn->num_bumps = st->num_bumps;
    for (int k = 0; k < fn->num_bumps; k++) {
        fn->r[k] = ib_from_exact(st->r_r[k]);
        fn->bump_c_r[k] = st->bump_c[k];
        fn->bump_w_r[k] = st->bump_w[k];
        fn->bc[k] = ib_from_exact(st->bump_c[k]);
        fn->bw[k] = ib_from_exact(st->bump_w[k]);
        IBall c2 = ib_sqr(fn->bc[k]), w2 = ib_sqr(fn->bw[k]);
        fn->bcw[k] = ib_add(c2, w2);
        fn->b_c2w2[k] = ib_sub(ib_mul_int(c2, 3), w2);
        fn->b_6ccw[k] = ib_mul(ib_mul_int(fn->bc[k], 6), fn->bcw[k]);
        fn->b_3cw2[k] = ib_mul_int(ib_sqr(fn->bcw[k]), 3);
    }
    IBall gp0 = fn->p[0];
    IBall gpp0 = ib_mul_int(fn->p[1], 2);
    for (int j = 0; j < 7; j++) {
        gp0 = ib_add(gp0, ib_mul_int(fn->c[j], fn->alphas[j]));
        gpp0 = ib_sub(gpp0, ib_mul_int(fn->c[j], fn->alphas[j] * fn->alphas[j]));
    }
    fn->gp0 = gp0;
    fn->s0 = ib_sub(gp0, (IBall){FB_ONE, FB_ONE});
    fn->gpp0 = gpp0;
    IBall one = {FB_ONE, FB_ONE};
    fn->F1 = reg_F(fn, one);
    fn->Fp1 = reg_Fp(fn, one);
}

static void smooth_remainders(const RegFunc *fn, ExactRat lam0_r,
                              IBall *out_Rg, IBall *out_Rgp, IBall *out_Rgpp,
                              IBall *out_Asum, IBall *out_Bsum) {
    IBall lam0 = ib_from_exact(lam0_r);
    IBall lam0_2 = ib_sqr(lam0);
    IBall r_g = {0, 0}, r_gp = {0, 0}, r_gpp = {0, 0};
    for (int k = 0; k < fn->num_bumps; k++) {
        if (!rat_lt(lam0_r, fn->bump_c_r[k])) die_msg("smooth_remainders: lam0 >= c_k");
        IBall dmin = ib_add(ib_sqr(ib_sub(fn->bc[k], lam0)), ib_sqr(fn->bw[k]));
        IBall dmin2 = ib_sqr(dmin), dmin3 = ib_mul(dmin2, dmin);
        IBall ark = ib_abs_ub(fn->r[k]);
        r_g = ib_add(r_g, ib_div(ark, dmin));
        IBall num_gp = ib_add(ib_add(lam0_2, ib_mul(ib_mul_int(fn->bc[k], 4), lam0)), ib_mul_int(fn->bcw[k], 3));
        r_gp = ib_add(r_gp, ib_mul(ark, ib_div(num_gp, dmin2)));
        IBall num_gpp = ib_mul_int(
            ib_add(ib_add(ib_mul(ib_abs_ub(fn->b_c2w2[k]), lam0_2), ib_mul(fn->b_6ccw[k], lam0)), fn->b_3cw2[k]),
            2);
        r_gpp = ib_add(r_gpp, ib_mul(ark, ib_div(num_gpp, dmin3)));
    }
    IBall poly_g = {0, 0}, poly_gp = {0, 0}, poly_gpp = {0, 0};
    IBall lp = {FB_ONE, FB_ONE};
    for (int m = 2; m < 5; m++) { /* degree m+1 = 3,4,5 */
        int deg = m + 1;
        IBall ap = ib_abs_ub(fn->p[m]);
        IBall term = ib_mul(ap, lp);
        poly_g = ib_add(poly_g, term);
        poly_gp = ib_add(poly_gp, ib_mul_int(term, deg));
        poly_gpp = ib_add(poly_gpp, ib_mul_int(term, deg * (deg - 1)));
        lp = ib_mul(lp, lam0);
    }
    IBall exp_sum = {0, 0};
    for (int j = 0; j < 7; j++) {
        int64_t a3 = (int64_t)fn->alphas[j] * fn->alphas[j] * fn->alphas[j];
        exp_sum = ib_add(exp_sum, ib_mul_int(ib_abs_ub(fn->c[j]), a3));
    }
    IBall Rg = ib_add(ib_add(poly_g, ib_div_int(exp_sum, 6)), r_g);
    IBall Rgp = ib_add(ib_add(poly_gp, ib_div_int(exp_sum, 2)), r_gp);
    IBall Rgpp = ib_add(ib_add(poly_gpp, exp_sum), r_gpp);
    IBall agpp0 = ib_abs_ub(fn->gpp0);
    *out_Rg = Rg; *out_Rgp = Rgp; *out_Rgpp = Rgpp;
    *out_Asum = ib_add(ib_div_int(agpp0, 2), ib_mul(Rg, lam0));
    *out_Bsum = ib_add(agpp0, ib_mul(Rgp, lam0));
}

static IBall reg_A_ub(const RegFunc *fn, ExactRat mu0_r) {
    IBall mu0 = ib_from_exact(mu0_r);
    if (fn->is_f03) {
        IBall one = {FB_ONE, FB_ONE};
        return ib_add(ib_add(ib_add(one, ib_div_int(mu0, 2)), ib_mul(fn->a1, ib_exp_neg(mu0))),
                      ib_add(ib_mul(fn->a2, mu0), ib_mul(fn->a3, ib_sqr(mu0))));
    }
    IBall Rg, Rgp, Rgpp, Asum, Bsum;
    smooth_remainders(fn, mu0_r, &Rg, &Rgp, &Rgpp, &Asum, &Bsum);
    IBall quad = ib_add(ib_div_int(fn->gpp0, 2), ib_mul(Rg, mu0));
    IBall extra = (quad.hi > 0) ? ib_mul((IBall){0, quad.hi}, mu0) : (IBall){0, 0};
    return ib_add(fn->gp0, extra);
}

/* ============================================================
 * 6. Stage Verification (returns 0 on PASS, nonzero on REJECT)
 * ============================================================ */

static int verify_f03_concavity(const RegFunc *f03) {
    IBall mu = ib_rat(1, 1000);
    IBall one = {FB_ONE, FB_ONE};
    IBall mu2 = ib_sqr(mu), mu3 = ib_mul(mu2, mu);
    IBall poly_ub = ib_add(ib_add(ib_abs_ub(f03->c_pp0), ib_mul(ib_abs_ub(f03->c_pp1), mu)),
                           ib_add(ib_mul(ib_abs_ub(f03->c_pp2), mu2), ib_mul(ib_abs_ub(f03->c_pp3), mu3)));
    IBall tail = ib_add(ib_neg(ib_div(one, ib_mul(mu, ib_add(one, mu)))), poly_ub);
    if (tail.hi >= 0) return -1;
    for (int i = 0; i < 50; i++) {
        IBall a = ib_rat(1000 + 49 * i * 20, 1000000);
        IBall b = ib_rat(1000 + 49 * (i + 1) * 20, 1000000);
        if (reg_Fpp(f03, (IBall){a.lo, b.hi}).hi >= 0) return -2;
    }
    for (int i = 0; i < 200; i++) {
        IBall a = ib_rat(200 + 19 * i, 4000);
        IBall b = ib_rat(200 + 19 * (i + 1), 4000);
        if (reg_Fpp(f03, (IBall){a.lo, b.hi}).hi >= 0) return -3;
    }
    if (f03->Fp1.lo <= 0) return -4;
    return 0;
}

static int verify_convex_tangent(const RegFunc *reg, ExactRat m_r, IBall c0, IBall c1, i128 *out_lo) {
    if (m_r.num == m_r.den) {
        IBall Gm = ib_sub(ib_add(c0, c1), reg->F1);
        IBall Gpm = ib_sub(c1, reg->Fp1);
        i128 pen = (Gpm.hi > 0) ? Gpm.hi : 0;
        i128 lb_lo = Gm.lo - pen;
        if (lb_lo <= 0) return -1;
        *out_lo = lb_lo;
        return 0;
    }
    if (m_r.num <= 0 || m_r.num >= m_r.den) return -2;
    IBall mb = ib_from_exact(m_r);
    IBall Fm = reg_F(reg, mb);
    IBall Fpm = reg_Fp(reg, mb);
    IBall Gm = ib_sub(ib_add(c0, ib_mul(c1, mb)), Fm);
    IBall Gpm = ib_sub(c1, Fpm);
    i128 num_rad = (2 * m_r.num >= m_r.den) ? m_r.num : (m_r.den - m_r.num);
    IBall rad = ib_rat(num_rad, m_r.den);
    IBall lb = ib_sub(Gm, ib_mul(ib_abs_ub(Gpm), rad));
    if (lb.lo <= 0) return -3;
    *out_lo = lb.lo;
    return 0;
}

static int verify_fpp_interval_rec(const RegFunc *fn, IBall a, IBall b, int depth) {
    IBall iv = {a.lo, b.hi};
    if (reg_Fpp(fn, iv).hi < 0) return 0;
    if (depth >= 12) return -1;
    i128 mid = (a.lo + b.hi) >> 1;
    if (mid <= a.lo || mid >= b.hi) return -1;
    IBall m = {mid, mid};
    if (verify_fpp_interval_rec(fn, a, m, depth + 1) != 0) return -1;
    if (verify_fpp_interval_rec(fn, m, b, depth + 1) != 0) return -1;
    return 0;
}

static int verify_stage(const StageData *st, const RegFunc *reg, RegFunc *out_fn,
                        IBall *out_expF1, i128 *out_min_psi, i128 *out_min_reg,
                        const char **err_out) {
    IBall one = {FB_ONE, FB_ONE};
    if (st->lam0.num <= 0 || !rat_lt(st->lam0, st->mu0)) { *err_out = "bad lam0/mu0"; return -1; }
    init_smooth(out_fn, st);

    /* (A) Global concavity F'' < 0 on (0, 1] and F'(1) > 0 */
    IBall Rg, Rgp, Rgpp, Asum, Bsum;
    smooth_remainders(out_fn, st->lam0, &Rg, &Rgp, &Rgpp, &Asum, &Bsum);
    IBall lam0_b = ib_from_exact(st->lam0);
    IBall tail_fpp = ib_add(ib_add(ib_neg(ib_div(one, lam0_b)), out_fn->gpp0), ib_mul(Rgpp, lam0_b));
    if (tail_fpp.hi >= 0) { *err_out = "tail concavity failed"; return -2; }

    /* Cover [lam0, 1] with adaptive interval bisection (proves F'' < 0 everywhere!) */
    ExactRat segs[6] = {
        st->lam0, {1, 200}, {1, 20}, {1, 5}, {3, 10}, {1, 1}
    };
    int seg_n[5] = {40, 40, 60, 80, 120};
    for (int g = 0; g < 5; g++) {
        ExactRat A = segs[g], B = segs[g + 1];
        for (int i = 0; i < seg_n[g]; i++) {
            i128 d = A.den * B.den * seg_n[g];
            i128 na = A.num * B.den * (seg_n[g] - i) + B.num * A.den * i;
            i128 nb = A.num * B.den * (seg_n[g] - i - 1) + B.num * A.den * (i + 1);
            IBall ia = ib_rat(na, d), ib = ib_rat(nb, d);
            if (verify_fpp_interval_rec(out_fn, ia, ib, 0) != 0) {
                *err_out = "body concavity failed";
                return -3;
            }
        }
    }
    if (out_fn->Fp1.lo <= 0) { *err_out = "F'(1) <= 0"; return -4; }

    /* (B) Analytic tail on (0, lam0] */
    if (st->tail_theta0.num <= 0 || st->tail_cM.num <= 0 || st->tail_gY.num <= 0) {
        *err_out = "non-positive tail params"; return -5;
    }
    if (st->tail_cM.num * st->lam0.num >= st->tail_cM.den * st->lam0.den ||
        st->tail_gY.num * st->lam0.num >= st->tail_gY.den * st->lam0.den) {
        *err_out = "tail domain violation"; return -6;
    }
    IBall th0 = ib_from_exact(st->tail_theta0);
    IBall cM = ib_from_exact(st->tail_cM);
    IBall gY = ib_from_exact(st->tail_gY);
    IBall mu0 = ib_from_exact(st->mu0);

    IBall B_lam0 = ib_mul(Bsum, lam0_b);
    IBall E1 = ib_exp(ib_add(ib_neg(out_fn->s0), B_lam0));
    IBall E3 = ib_exp(ib_sub(ib_neg(out_fn->s0), B_lam0));
    IBall d1 = ib_sub(one, ib_mul(lam0_b, E1));
    IBall d2 = ib_sub(one, ib_mul(cM, lam0_b));
    if (d1.lo <= 0 || d2.lo <= 0) { *err_out = "tail denom <= 0"; return -7; }
    IBall E2 = ib_div(E1, ib_mul(d1, d2));
    IBall c2 = ib_div(cM, d2);
    IBall w_min = ib_add(E3, ib_div(cM, th0));
    IBall one_p_th0 = ib_add(one, th0);
    IBall K_tail = ib_add(
        ib_sub(ib_sub(ib_add(one, out_fn->s0), ib_mul(Asum, lam0_b)),
               ib_div(ib_add(ib_mul(th0, E2), c2), one_p_th0)),
        ib_div(ib_add(ib_mul(th0, ib_ln(gY)), ib_ln(cM)), one_p_th0));
    if (K_tail.lo <= 0) { *err_out = "tail K_tail <= 0"; return -8; }

    IBall A_reg = reg_A_ub(reg, st->mu0);
    IBall sideA_sm = ib_sub(w_min, ib_mul(gY, ib_exp(ib_sub(A_reg, one))));
    if (sideA_sm.lo <= 0) { *err_out = "tail sideA_sm <= 0"; return -9; }
    IBall neg_ln_gY_lam0 = ib_neg(ib_ln(ib_mul(gY, lam0_b)));
    IBall sideA_bg = ib_sub(neg_ln_gY_lam0, ib_div(reg_F(reg, mu0), mu0));
    if (sideA_bg.lo <= 0) { *err_out = "tail sideA_bg <= 0"; return -10; }
    IBall sideB = ib_sub(neg_ln_gY_lam0, reg->F1);
    if (sideB.lo <= 0) { *err_out = "tail sideB <= 0"; return -11; }

    /* (C) Mesh & continuity seams */
    int N = st->num_cells;
    if (N < 1) { *err_out = "N < 1"; return -12; }
    if (!rat_eq(st->nodes[0], st->lam0) || !rat_eq(st->nodes[N], (ExactRat){1, 1})) {
        *err_out = "mesh endpoints mismatch"; return -13;
    }
    /* M_nodes[0] == c_M * lam0 */
    if (st->M_nodes[0].num * st->tail_cM.den * st->lam0.den !=
        st->tail_cM.num * st->lam0.num * st->M_nodes[0].den) {
        *err_out = "M continuity seam broken"; return -14;
    }
    if (st->has_const_theta) {
        if (!rat_eq(st->const_theta, st->tail_theta0) || st->const_theta.num <= 0) {
            *err_out = "const_theta != theta0"; return -15;
        }
    } else {
        if (!st->theta_nodes || !rat_eq(st->theta_nodes[0], st->tail_theta0)) {
            *err_out = "Theta continuity seam broken"; return -16;
        }
    }
    for (int i = 0; i < N; i++) {
        if (!rat_lt(st->nodes[i], st->nodes[i + 1])) { *err_out = "mesh non-increasing"; return -17; }
    }
    for (int i = 0; i <= N; i++) {
        if (st->M_nodes[i].num <= 0 || st->M_nodes[i].num >= st->M_nodes[i].den) {
            *err_out = "M out of (0,1)"; return -18;
        }
        if (!st->has_const_theta && st->theta_nodes[i].num <= 0) {
            *err_out = "theta <= 0"; return -19;
        }
    }

    /* Precompute node evaluations */
    size_t nn = (size_t)(N + 1);
    IBall *lam_b = (IBall *)malloc(nn * sizeof(IBall));
    IBall *F_nd = (IBall *)malloc(nn * sizeof(IBall));
    IBall *log_p_nd = (IBall *)malloc(nn * sizeof(IBall));
    IBall *inv_1mM = (IBall *)malloc(nn * sizeof(IBall));
    IBall *ln_1mM = (IBall *)malloc(nn * sizeof(IBall));
    IBall *ln_M = (IBall *)malloc(nn * sizeof(IBall));
    IBall *w_nd = st->has_const_theta ? NULL : (IBall *)malloc(nn * sizeof(IBall));
    IBall *omw_nd = st->has_const_theta ? NULL : (IBall *)malloc(nn * sizeof(IBall));
    IBall *inv_th = st->has_const_theta ? NULL : (IBall *)malloc(nn * sizeof(IBall));

    for (int i = 0; i <= N; i++) {
        lam_b[i] = ib_from_exact(st->nodes[i]);
        F_nd[i] = reg_F(out_fn, lam_b[i]);
        IBall Fp = reg_Fp(out_fn, lam_b[i]);
        log_p_nd[i] = ib_ln(ib_sub(one, ib_exp_neg(Fp)));
        ExactRat m = st->M_nodes[i];
        inv_1mM[i] = ib_rat(m.den, m.den - m.num);
        ln_1mM[i] = ib_ln(ib_rat(m.den - m.num, m.den));
        ln_M[i] = ib_ln(ib_from_exact(m));
        if (!st->has_const_theta) {
            ExactRat t = st->theta_nodes[i];
            w_nd[i] = ib_rat(t.num, t.num + t.den);
            omw_nd[i] = ib_rat(t.den, t.num + t.den);
            inv_th[i] = ib_rat(t.den, t.num);
        }
    }

    IBall w_c = {0, 0}, omw_c = {0, 0}, inv_th_c = {0, 0};
    if (st->has_const_theta) {
        ExactRat t = st->const_theta;
        w_c = ib_rat(t.num, t.num + t.den);
        omw_c = ib_rat(t.den, t.num + t.den);
        inv_th_c = ib_rat(t.den, t.num);
    }

    int rc = 0;
    i128 min_psi = ((i128)1 << 120), min_reg = ((i128)1 << 120);

    for (int i = 0; i < N; i++) {
        ExactRat la_r = st->nodes[i], lb_r = st->nodes[i + 1];
        ExactRat al_r = st->alpha_cells[i], be_r = st->beta_cells[i];
        /* Exact rational guard: beta <= 0 AND 1 + lb * beta >= 0 */
        if (be_r.num > 0 || lb_r.den * be_r.den + lb_r.num * be_r.num < 0) {
            *err_out = "beta guard failed"; rc = -20; break;
        }
        int idx_Mlo = rat_le(st->M_nodes[i], st->M_nodes[i + 1]) ? i : (i + 1);
        int idx_Mhi = (idx_Mlo == i) ? (i + 1) : i;

        IBall inv_th_lo, inv_th_hi;
        IBall w_arr[2], omw_arr[2];
        int nw = 1;
        if (st->has_const_theta) {
            inv_th_lo = inv_th_hi = inv_th_c;
            w_arr[0] = w_c; omw_arr[0] = omw_c;
        } else {
            if (rat_le(st->theta_nodes[i], st->theta_nodes[i + 1])) {
                inv_th_hi = inv_th[i]; inv_th_lo = inv_th[i + 1];
            } else {
                inv_th_hi = inv_th[i + 1]; inv_th_lo = inv_th[i];
            }
            w_arr[0] = w_nd[i]; omw_arr[0] = omw_nd[i];
            if (!rat_eq(st->theta_nodes[i], st->theta_nodes[i + 1])) {
                nw = 2; w_arr[1] = w_nd[i + 1]; omw_arr[1] = omw_nd[i + 1];
            }
        }

        IBall log_p_hi = log_p_nd[i], log_p_lo = log_p_nd[i + 1];
        IBall L_min = ib_add(ib_mul(log_p_lo, inv_1mM[idx_Mhi]), ib_mul(ln_1mM[idx_Mhi], inv_th_hi));
        IBall L_max = ib_add(ib_mul(log_p_hi, inv_1mM[idx_Mlo]), ib_mul(ln_1mM[idx_Mlo], inv_th_lo));
        if (L_max.hi >= 0) { *err_out = "L_max >= 0"; rc = -21; break; }

        IBall al_b = ib_from_exact(al_r), be_b = ib_from_exact(be_r);
        IBall L1 = {L_min.lo, L_min.lo}, L2 = {L_max.hi, L_max.hi};
        IBall LY1 = ib_add(al_b, ib_mul(be_b, L1));
        IBall LY2 = ib_add(al_b, ib_mul(be_b, L2));
        if (LY1.hi >= 0 || LY2.hi >= 0) { *err_out = "LY >= 0"; rc = -22; break; }

        IBall LY1_hi = {LY1.hi, LY1.hi}, LY2_hi = {LY2.hi, LY2.hi};
        i128 rA1 = 0, rB1 = 0, rA2 = 0, rB2 = 0;
        if (verify_convex_tangent(reg, st->mA1_cells[i], ib_neg(L1), ib_neg(LY1_hi), &rA1) != 0 ||
            verify_convex_tangent(reg, st->mB1_cells[i], ib_neg(LY1_hi), ib_neg(L1), &rB1) != 0 ||
            verify_convex_tangent(reg, st->mA2_cells[i], ib_neg(L2), ib_neg(LY2_hi), &rA2) != 0 ||
            verify_convex_tangent(reg, st->mB2_cells[i], ib_neg(LY2_hi), ib_neg(L2), &rB2) != 0) {
            *err_out = "two-sided convex tangent failed"; rc = -23; break;
        }
        i128 rmin = rA1;
        if (rB1 < rmin) rmin = rB1;
        if (rA2 < rmin) rmin = rA2;
        if (rB2 < rmin) rmin = rB2;
        if (rmin < min_reg) min_reg = rmin;

        /* Exact 8-corner concavity check */
        IBall c1_a = ib_rat(la_r.den * be_r.den + la_r.num * be_r.num, la_r.den * be_r.den);
        IBall c1_b = ib_rat(lb_r.den * be_r.den + lb_r.num * be_r.num, lb_r.den * be_r.den);
        IBall la_al = ib_mul(lam_b[i], al_b);
        IBall lb_al = ib_mul(lam_b[i + 1], al_b);
        int nm = rat_eq(st->M_nodes[i], st->M_nodes[i + 1]) ? 1 : 2;
        int m_idx[2] = {i, i + 1};
        i128 cell_min = ((i128)1 << 120);
        for (int mi = 0; mi < nm; mi++) {
            int k = m_idx[mi];
            IBall aM = ib_mul(log_p_lo, inv_1mM[k]);
            IBall bM = ln_1mM[k], lM = ln_M[k];
            IBall twa = ib_add(ib_mul(c1_a, aM), la_al);
            IBall twb = ib_add(ib_mul(c1_b, aM), lb_al);
            IBall toma = ib_add(ib_mul(c1_a, bM), ib_mul(lam_b[i], lM));
            IBall tomb = ib_add(ib_mul(c1_b, bM), ib_mul(lam_b[i + 1], lM));
            for (int wi = 0; wi < nw; wi++) {
                IBall va = ib_add(F_nd[i], ib_add(ib_mul(w_arr[wi], twa), ib_mul(omw_arr[wi], toma)));
                IBall vb = ib_add(F_nd[i + 1], ib_add(ib_mul(w_arr[wi], twb), ib_mul(omw_arr[wi], tomb)));
                i128 vlo = (va.lo < vb.lo) ? va.lo : vb.lo;
                if (vlo <= 0) { *err_out = "8-corner Psi <= 0"; rc = -24; break; }
                if (vlo < cell_min) cell_min = vlo;
            }
            if (rc != 0) break;
        }
        if (rc != 0) break;
        if (cell_min < min_psi) min_psi = cell_min;
    }

    free(lam_b); free(F_nd); free(log_p_nd); free(inv_1mM); free(ln_1mM); free(ln_M);
    free(w_nd); free(omw_nd); free(inv_th);
    if (rc != 0) return rc;
    *out_expF1 = ib_exp(out_fn->F1);
    *out_min_psi = min_psi;
    *out_min_reg = min_reg;
    return 0;
}

/* ============================================================
 * 7. Literature Calibration, Refutations & 10 Tamper Controls
 * ============================================================ */

static void verify_literature(const RegFunc *f03) {
    char b1[96], b2[96];
    IBall ef03 = ib_exp(f03->F1);
    IBall lo_ref = ib_rat(3799202739LL, 1000000000LL);
    IBall hi_ref = ib_rat(3799202740LL, 1000000000LL);
    if (!(lo_ref.hi < ef03.lo && ef03.hi < hi_ref.lo)) die_msg("GNNW2024 calibration failed");
    ib_format_dec(ef03, 10, b1, sizeof(b1));
    printf("  [PASS] [GNNW2024] v2 baseline calibrated: exp(F_0.03(1)) in %s\n", b1);

    /* [WMR2026] (0.25, 0.9988) refutation: Orientation A passes, Orientation B fails at u=0.01,
     * AND unconditional Erdos (1947) violation at nu=0.01, p_red=0.967 */
    RegFunc f033;
    init_f03(&f033, 33, 1000);
    IBall lx = ib_ln(ib_rat(1, 4));
    IBall ly = ib_ln(ib_rat(9988, 10000));
    i128 dummy = 0;
    if (verify_convex_tangent(&f033, (ExactRat){1, 1}, ib_neg(lx), ib_neg(ly), &dummy) != 0)
        die_msg("WMR2026 Orient A unexpectedly failed");
    IBall u01 = ib_rat(1, 100);
    IBall ob = ib_sub(ib_sub(ib_neg(ly), ib_mul(u01, lx)), reg_F(&f033, u01));
    if (ob.hi >= 0) die_msg("WMR2026 Orient B did not fail");
    /* Erdos(1947) lower bound vs (0.25, 0.9988) claimed upper bound: */
    IBall erd1 = ib_div_int(ib_ln(ib_rat(1000, 967)), 2);
    IBall erd2 = ib_div_int(ib_ln(ib_rat(1000, 33)), 200);
    IBall wmr_ub = ib_sub(ib_neg(ly), ib_mul(u01, lx));
    if (!(wmr_ub.hi < erd1.lo && wmr_ub.hi < erd2.lo)) die_msg("Erdos 1947 refutation failed");
    ib_format_dec(ob, 8, b1, sizeof(b1));
    printf("  [PASS] [WMR2026] (0.25, 0.9988) refuted: Orient B margin %s < 0 & violates Erdos(1947)\n", b1);

    /* [Gri26] / GNNW v1 Lemma 14 counterexamples (alpha = 0.14 * e^-1) */
    IBall em1 = exp_neg_scalar(FB_ONE);
    IBall alpha = ib_mul(ib_rat(14, 100), em1);
    IBall u05 = ib_rat(1, 20), one = {FB_ONE, FB_ONE};
    IBall x1 = ib_rat(6, 100);
    IBall y1 = ib_mul(ib_exp(alpha), ib_sub(one, x1));
    IBall c1 = ib_sub(ib_sub(ib_neg(ib_ln(y1)), ib_mul(u05, ib_ln(x1))), reg_F(f03, u05));
    IBall x2 = ib_rat(94, 100);
    IBall y2 = ib_sub(one, ib_mul(x2, ib_exp_neg(alpha)));
    IBall c2 = ib_sub(ib_sub(ib_neg(ib_ln(x2)), ib_mul(u05, ib_ln(y2))), reg_F(f03, u05));
    if (c1.hi >= 0 || c2.hi >= 0) die_msg("GNNW v1 Lemma 14 refutation failed");
    ib_format_dec(c1, 6, b1, sizeof(b1));
    ib_format_dec(c2, 6, b2, sizeof(b2));
    printf("  [PASS] [Gri26]/GNNW-v1 Lemma 14 refuted: Claim 1 %s < 0, Claim 2 %s < 0\n", b1, b2);
}

static void run_tamper_suite(StageData *st1, const RegFunc *f03, IBall trackA_final_exp) {
    printf("\n--- C11 Adversarial Tamper Suite (10 Tests) ---\n");
    RegFunc tmp_fn;
    IBall tmp_exp;
    i128 mp = 0, mr = 0;
    const char *err = NULL;

    /* T1: Lowered claimed bound 3758/1000 */
    if (trackA_final_exp.hi < ib_rat(3758, 1000).lo) die_msg("T1 failed to reject");
    printf("  [REJECTED OK] T01 Lowered bound 3758/1000\n");

    /* T2: Inflate cell alpha (+0.005) */
    int mid = st1->num_cells / 2;
    ExactRat orig = st1->alpha_cells[mid];
    st1->alpha_cells[mid] = (ExactRat){orig.num * 200 + orig.den, orig.den * 200};
    if (verify_stage(st1, f03, &tmp_fn, &tmp_exp, &mp, &mr, &err) == 0) die_msg("T2 failed to reject");
    printf("  [REJECTED OK] T02 Alpha inflated (+0.005): %s\n", err);
    st1->alpha_cells[mid] = orig;

    /* T3: Deflate cell alpha (-0.005) */
    st1->alpha_cells[mid] = (ExactRat){orig.num * 200 - orig.den, orig.den * 200};
    if (verify_stage(st1, f03, &tmp_fn, &tmp_exp, &mp, &mr, &err) == 0) die_msg("T3 failed to reject");
    printf("  [REJECTED OK] T03 Alpha deflated (-0.005): %s\n", err);
    st1->alpha_cells[mid] = orig;

    /* T4: Corrupt beta so 1 + lb*beta < 0 */
    orig = st1->beta_cells[st1->num_cells - 1];
    st1->beta_cells[st1->num_cells - 1] = (ExactRat){-10001, 10000};
    if (verify_stage(st1, f03, &tmp_fn, &tmp_exp, &mp, &mr, &err) == 0) die_msg("T4 failed to reject");
    printf("  [REJECTED OK] T04 Beta violates 1+lb*beta>=0: %s\n", err);
    st1->beta_cells[st1->num_cells - 1] = orig;

    /* T5: Mesh non-increasing node */
    orig = st1->nodes[50];
    st1->nodes[50] = st1->nodes[49];
    if (verify_stage(st1, f03, &tmp_fn, &tmp_exp, &mp, &mr, &err) == 0) die_msg("T5 failed to reject");
    printf("  [REJECTED OK] T05 Duplicate mesh node: %s\n", err);
    st1->nodes[50] = orig;

    /* T6: Broken M seam at lam0 */
    orig = st1->M_nodes[0];
    st1->M_nodes[0] = (ExactRat){orig.num + 1, orig.den};
    if (verify_stage(st1, f03, &tmp_fn, &tmp_exp, &mp, &mr, &err) == 0) die_msg("T6 failed to reject");
    printf("  [REJECTED OK] T06 Broken M seam: %s\n", err);
    st1->M_nodes[0] = orig;

    /* T7: Broken Theta seam at lam0 */
    orig = st1->theta_nodes[0];
    st1->theta_nodes[0] = (ExactRat){orig.num + 1, orig.den};
    if (verify_stage(st1, f03, &tmp_fn, &tmp_exp, &mp, &mr, &err) == 0) die_msg("T7 failed to reject");
    printf("  [REJECTED OK] T07 Broken Theta seam: %s\n", err);
    st1->theta_nodes[0] = orig;

    /* T8: Flip concavity (p_2 += 2) */
    orig = st1->p_r[1];
    st1->p_r[1] = (ExactRat){orig.num + 2 * orig.den, orig.den};
    if (verify_stage(st1, f03, &tmp_fn, &tmp_exp, &mp, &mr, &err) == 0) die_msg("T8 failed to reject");
    printf("  [REJECTED OK] T08 Global concavity violation: %s\n", err);
    st1->p_r[1] = orig;

    /* T9: Tail gamma_Y inflated */
    orig = st1->tail_gY;
    st1->tail_gY = (ExactRat){6, 1};
    if (verify_stage(st1, f03, &tmp_fn, &tmp_exp, &mp, &mr, &err) == 0) die_msg("T9 failed to reject");
    printf("  [REJECTED OK] T09 Tail gamma_Y inflated: %s\n", err);
    st1->tail_gY = orig;

    /* T10: Corrupted Orientation-B witness mB2 */
    orig = st1->mB2_cells[mid];
    st1->mB2_cells[mid] = (ExactRat){1, 100};
    if (verify_stage(st1, f03, &tmp_fn, &tmp_exp, &mp, &mr, &err) == 0) die_msg("T10 failed to reject");
    printf("  [REJECTED OK] T10 Corrupted Orient-B witness: %s\n", err);
    st1->mB2_cells[mid] = orig;

    printf("  ==> ALL 10 C11 TAMPER TESTS STRICTLY REJECTED!\n");
}

static long long now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (long long)ts.tv_sec * 1000LL + (long long)(ts.tv_nsec / 1000000L);
}

static IBall verify_track(const char *label, const TrackData *tr, const RegFunc *f03) {
    printf("\n--- Verifying %s ---\n", label);
    long long t0 = now_ms();
    RegFunc reg = *f03;
    IBall final_exp = {0, 0};
    for (int s = 0; s < tr->num_stages; s++) {
        long long ts = now_ms();
        RegFunc next_fn;
        i128 min_psi = 0, min_reg = 0;
        const char *err = NULL;
        if (verify_stage(&tr->stages[s], &reg, &next_fn, &final_exp, &min_psi, &min_reg, &err) != 0) {
            fprintf(stderr, "FAIL %s Stage %d: %s\n", label, tr->stages[s].stage, err);
            exit(1);
        }
        char be[96], bp[96], br[96];
        ib_format_dec(final_exp, 10, be, sizeof(be));
        ib_format_dec((IBall){min_psi, min_psi}, 10, bp, sizeof(bp));
        ib_format_dec((IBall){min_reg, min_reg}, 10, br, sizeof(br));
        printf("  Stage %d: PASS (%d cells, %lld ms) | exp(F(1)) in %s | min_psi=%s | min_reg=%s\n",
               tr->stages[s].stage, tr->stages[s].num_cells, now_ms() - ts, be, bp, br);
        reg = next_fn;
    }
    IBall claimed = ib_from_exact(tr->claimed_bound);
    IBall tight = ib_from_exact(tr->tight_bound);
    if (!(final_exp.hi < claimed.lo && final_exp.hi < tight.lo)) {
        fprintf(stderr, "FAIL %s: endpoint exceeds claimed/tight rational bound!\n", label);
        exit(1);
    }
    char be[96];
    ib_format_dec(final_exp, 12, be, sizeof(be));
    printf("  ==> %s CERTIFIED: C_17a <= %lld/%lld (< %lld/%lld) [exp(F_S(1)) in %s] in %lld ms\n",
           label, (long long)tr->tight_bound.num, (long long)tr->tight_bound.den,
           (long long)tr->claimed_bound.num, (long long)tr->claimed_bound.den,
           be, now_ms() - t0);
    return final_exp;
}

int main(int argc, char **argv) {
    long long t_start = now_ms();
    init_ln_table();

    /* Basic transcendental self-check */
    IBall em1 = exp_neg_scalar(FB_ONE), ep1 = exp_pos_scalar(FB_ONE);
    IBall prod = ib_mul(em1, ep1);
    if (!(prod.lo <= FB_ONE && FB_ONE <= prod.hi)) die_msg("exp(-1)*exp(1) != 1");
    IBall lne = ib_ln(ep1);
    if (!(lne.lo <= FB_ONE && FB_ONE <= lne.hi)) die_msg("ln(exp(1)) != 1");
    char bln2[96];
    ib_format_dec(LN2, 18, bln2, sizeof(bln2));
    printf("[PASS] C11 80-bit exact fixed-point self-checks (ZERO floats, ln 2 in %s)\n", bln2);

    const char *path = (argc > 1) ? argv[1] : "cert_17a_asym.json";
    FILE *fp = fopen(path, "rb");
    if (!fp) die_msg("Cannot open cert JSON file");
    fseek(fp, 0, SEEK_END);
    long fsz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)fsz + 1);
    if (!buf) die_msg("OOM reading JSON");
    if (fread(buf, 1, (size_t)fsz, fp) != (size_t)fsz) die_msg("Short read");
    buf[fsz] = '\0';
    fclose(fp);

    TrackData trackA, trackB;
    int gotA = 0, gotB = 0;
    JCur cur = {buf};
    j_expect(&cur, '{');
    for (;;) {
        char key[64], sval[128];
        j_read_str(&cur, key, sizeof(key));
        j_expect(&cur, ':');
        if (strcmp(key, "schema") == 0) {
            j_read_str(&cur, sval, sizeof(sval));
            if (strcmp(sval, "ramsey_17a_asymmetric_cert_v3") != 0) die_msg("Unexpected schema");
        } else if (strcmp(key, "track_A_varying_theta") == 0) {
            j_read_track(&cur, &trackA); gotA = 1;
        } else if (strcmp(key, "track_B_const_theta_3_4") == 0) {
            j_read_track(&cur, &trackB); gotB = 1;
        } else {
            j_skip_val(&cur);
        }
        j_ws(&cur);
        if (*cur.p == ',') { cur.p++; continue; }
        j_expect(&cur, '}');
        break;
    }
    if (!gotA || !gotB) die_msg("Missing tracks in JSON");
    printf("Parsed %s (%ld bytes) in %lld ms\n", path, fsz, now_ms() - t_start);

    RegFunc f03;
    init_f03(&f03, 3, 100);
    if (verify_f03_concavity(&f03) != 0) die_msg("F_{0.03} concavity failed");
    printf("[PASS] Baseline F_{0.03} global strict concavity F'' < 0 and F'(1) > 0 verified!\n");

    printf("\n--- C11 Literature Calibration & Refutations ---\n");
    verify_literature(&f03);

    IBall expA = verify_track("Track A (Smooth Theta(lambda))", &trackA, &f03);
    (void)verify_track("Track B (Constant Theta = 3/4)", &trackB, &f03);
    run_tamper_suite(&trackA.stages[0], &f03, expA);

    printf("\n============================================================\n");
    printf("ALL C11 EXACT CHECKS PASSED IN %lld ms (ZERO FLOATS, -Werror)!\n", now_ms() - t_start);
    printf("============================================================\n");
    free(buf);
    return 0;
}
