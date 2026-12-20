/*
 * c18a_verify_c99.c — Standalone Zero-Dependency ISO C99 Exact Arbitrary-Precision
 * Verifier for Constant 18a (Marton's Conjecture / Polynomial Freiman-Ruzsa Upper Bound).
 *
 * ZERO third-party libraries (no GMP, no OpenSSL, no zlib, no libc JSON libs).
 * ZERO floating-point arithmetic anywhere (strictly exact arbitrary-precision BigInt/BigRat).
 * Compiles cleanly with:
 *   cc -std=c99 -Wall -Wextra -Werror -O3 c18a_verify_c99.c -o c18a_verify_c99
 *   cc -std=c99 -Wall -Wextra -Werror -O1 -g -fsanitize=address,undefined c18a_verify_c99.c -o c18a_verify_c99_san
 *
 * Independently verifies from first principles:
 *   1. Arbitrary-precision JSON certificate parsing (exact decimal strings & rationals).
 *   2. Exact DAG structure: all klbranch0..N-1 precede klstep0..M-1, every klbranch has
 *      0 < bound < 1, elementary_start = 16, kl_trial > 0, positive kl_curve pairs.
 *   3. Independent clean-room 256-bit GF(2) Diagram("kl") engine (RREF, connected blocks,
 *      orthogonal dual, parallel/series collapse, basis_histogram canonicalization, H, h, R,
 *      distance, cost, cyclic, and full ALLOWED_KL_TAGS dispatch with anti-tautology guards).
 *   4. Exact zero-residual arbitrary-precision coordinate replay of EVERY klstep identity!
 *   5. Exact rational descent chain (kl_cap >= prior_bound, bound < kl_cap) and strict beat
 *      over [Tir2026-18a-v2] (498396287/100000000) and [U2026] (312380397/62500000).
 *   6. 10/10 planted-error adversarial negative controls (--self-test).
 *
 * Usage:
 *   ./c18a_verify_c99 c18a_cert.json [--self-test] [--quiet]
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * 1. Arbitrary-Precision Signed BigInt (base 10^9) & Exact BigRat
 * ========================================================================= */

#define BI_BASE 1000000000ULL
#define BI_BASE_U32 1000000000U

typedef struct {
    uint32_t *d;
    int len;
    int cap;
    int neg; /* 0 for >= 0, 1 for < 0 (zero always has len=0, neg=0) */
} BigInt;

static void bi_init(BigInt *a) {
    a->d = NULL;
    a->len = 0;
    a->cap = 0;
    a->neg = 0;
}

static void bi_free(BigInt *a) {
    free(a->d);
    a->d = NULL;
    a->len = 0;
    a->cap = 0;
    a->neg = 0;
}

static void bi_reserve(BigInt *a, int n) {
    if (n <= a->cap) return;
    int nc = a->cap ? a->cap : 8;
    while (nc < n) nc *= 2;
    uint32_t *nd = (uint32_t *)realloc(a->d, (size_t)nc * sizeof(uint32_t));
    if (!nd) { fprintf(stderr, "OOM in BigInt\n"); exit(2); }
    a->d = nd;
    a->cap = nc;
}

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) a->len--;
    if (a->len == 0) a->neg = 0;
}

static void bi_set_i64(BigInt *a, int64_t v) {
    a->len = 0;
    a->neg = 0;
    if (v == 0) return;
    uint64_t uv;
    if (v < 0) { a->neg = 1; uv = (uint64_t)(-(v + 1)) + 1ULL; }
    else { uv = (uint64_t)v; }
    bi_reserve(a, 3);
    while (uv > 0) {
        a->d[a->len++] = (uint32_t)(uv % BI_BASE);
        uv /= BI_BASE;
    }
}

static void bi_copy(BigInt *dst, const BigInt *src) {
    if (dst == src) return;
    bi_reserve(dst, src->len);
    if (src->len > 0) memcpy(dst->d, src->d, (size_t)src->len * sizeof(uint32_t));
    dst->len = src->len;
    dst->neg = src->neg;
}

static int bi_is_zero(const BigInt *a) { return a->len == 0; }

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (int i = a->len - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->neg != b->neg) return a->neg ? -1 : 1;
    int c = bi_cmp_abs(a, b);
    return a->neg ? -c : c;
}

static int bi_from_dec(BigInt *a, const char *s, int allow_neg) {
    a->len = 0;
    a->neg = 0;
    if (!s || !*s) return 0;
    int neg = 0;
    if (*s == '-') {
        if (!allow_neg) return 0;
        neg = 1;
        s++;
    }
    if (!*s) return 0;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9') return 0;
    }
    while (*s == '0' && s[1] != '\0') s++;
    size_t slen = strlen(s);
    int nlimbs = (int)((slen + 8) / 9);
    bi_reserve(a, nlimbs);
    a->len = 0;
    for (int end = (int)slen; end > 0; end -= 9) {
        int start = end - 9;
        if (start < 0) start = 0;
        uint32_t v = 0;
        for (int i = start; i < end; ++i) v = v * 10U + (uint32_t)(s[i] - '0');
        a->d[a->len++] = v;
    }
    a->neg = neg;
    bi_norm(a);
    return 1;
}

static void bi_add_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    int n = (a->len > b->len) ? a->len : b->len;
    bi_reserve(out, n + 1);
    uint64_t carry = 0;
    for (int i = 0; i < n; ++i) {
        uint64_t av = (i < a->len) ? a->d[i] : 0;
        uint64_t bv = (i < b->len) ? b->d[i] : 0;
        uint64_t sum = av + bv + carry;
        if (sum >= BI_BASE) { out->d[i] = (uint32_t)(sum - BI_BASE); carry = 1; }
        else { out->d[i] = (uint32_t)sum; carry = 0; }
    }
    out->len = n;
    if (carry) out->d[out->len++] = 1;
    out->neg = 0;
    bi_norm(out);
}

/* Requires |a| >= |b| */
static void bi_sub_abs(BigInt *out, const BigInt *a, const BigInt *b) {
    bi_reserve(out, a->len);
    int64_t borrow = 0;
    for (int i = 0; i < a->len; ++i) {
        int64_t av = (int64_t)a->d[i];
        int64_t bv = (i < b->len) ? (int64_t)b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) { diff += (int64_t)BI_BASE; borrow = 1; }
        else borrow = 0;
        out->d[i] = (uint32_t)diff;
    }
    out->len = a->len;
    out->neg = 0;
    bi_norm(out);
}

static void bi_add(BigInt *out, const BigInt *a, const BigInt *b) {
    BigInt tmp; bi_init(&tmp);
    if (a->neg == b->neg) {
        bi_add_abs(&tmp, a, b);
        tmp.neg = a->neg;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) { bi_set_i64(&tmp, 0); }
        else if (c > 0) { bi_sub_abs(&tmp, a, b); tmp.neg = a->neg; }
        else { bi_sub_abs(&tmp, b, a); tmp.neg = b->neg; }
    }
    bi_norm(&tmp);
    bi_copy(out, &tmp);
    bi_free(&tmp);
}

static void bi_mul(BigInt *out, const BigInt *a, const BigInt *b) {
    if (a->len == 0 || b->len == 0) { bi_set_i64(out, 0); return; }
    BigInt tmp; bi_init(&tmp);
    int n = a->len + b->len;
    bi_reserve(&tmp, n);
    memset(tmp.d, 0, (size_t)n * sizeof(uint32_t));
    for (int i = 0; i < a->len; ++i) {
        uint64_t carry = 0;
        uint64_t ai = a->d[i];
        for (int j = 0; j < b->len; ++j) {
            uint64_t cur = tmp.d[i + j] + ai * b->d[j] + carry;
            tmp.d[i + j] = (uint32_t)(cur % BI_BASE);
            carry = cur / BI_BASE;
        }
        int k = i + b->len;
        while (carry > 0) {
            uint64_t cur = tmp.d[k] + carry;
            tmp.d[k] = (uint32_t)(cur % BI_BASE);
            carry = cur / BI_BASE;
            k++;
        }
    }
    tmp.len = n;
    tmp.neg = (a->neg != b->neg);
    bi_norm(&tmp);
    bi_copy(out, &tmp);
    bi_free(&tmp);
}

static void bi_mul_u32(BigInt *out, const BigInt *a, uint32_t m) {
    if (a->len == 0 || m == 0) { bi_set_i64(out, 0); return; }
    BigInt tmp; bi_init(&tmp);
    bi_reserve(&tmp, a->len + 1);
    uint64_t carry = 0;
    for (int i = 0; i < a->len; ++i) {
        uint64_t cur = (uint64_t)a->d[i] * m + carry;
        tmp.d[i] = (uint32_t)(cur % BI_BASE);
        carry = cur / BI_BASE;
    }
    tmp.len = a->len;
    if (carry > 0) tmp.d[tmp.len++] = (uint32_t)carry;
    tmp.neg = a->neg;
    bi_norm(&tmp);
    bi_copy(out, &tmp);
    bi_free(&tmp);
}

/* Exact unsigned divmod: a = q * b + r (b > 0). Only needed for small/medium GCD & scaling. */
static uint32_t bi_divmod_u32(BigInt *q, const BigInt *a, uint32_t d) {
    BigInt tmp; bi_init(&tmp);
    bi_reserve(&tmp, a->len);
    uint64_t rem = 0;
    for (int i = a->len - 1; i >= 0; --i) {
        uint64_t cur = rem * BI_BASE + a->d[i];
        tmp.d[i] = (uint32_t)(cur / d);
        rem = cur % d;
    }
    tmp.len = a->len;
    tmp.neg = a->neg;
    bi_norm(&tmp);
    if (q) bi_copy(q, &tmp);
    bi_free(&tmp);
    return (uint32_t)rem;
}

static void bi_divmod_abs(BigInt *q_out, BigInt *r_out, const BigInt *a_in, const BigInt *b_in) {
    if (b_in->len == 0) { fprintf(stderr, "Division by zero\n"); exit(2); }
    if (bi_cmp_abs(a_in, b_in) < 0) {
        if (q_out) bi_set_i64(q_out, 0);
        if (r_out) { bi_copy(r_out, a_in); r_out->neg = 0; }
        return;
    }
    if (b_in->len == 1) {
        BigInt q; bi_init(&q);
        uint32_t rem = bi_divmod_u32(&q, a_in, b_in->d[0]);
        q.neg = 0;
        if (q_out) bi_copy(q_out, &q);
        if (r_out) bi_set_i64(r_out, (int64_t)rem);
        bi_free(&q);
        return;
    }
    /* Knuth-style base 10^9 long division via binary search per limb */
    BigInt q, r, prod;
    bi_init(&q); bi_init(&r); bi_init(&prod);
    bi_reserve(&q, a_in->len);
    memset(q.d, 0, (size_t)a_in->len * sizeof(uint32_t));
    q.len = a_in->len;
    for (int i = a_in->len - 1; i >= 0; --i) {
        /* r = r * BASE + a_in->d[i] */
        if (r.len > 0) {
            bi_reserve(&r, r.len + 1);
            memmove(r.d + 1, r.d, (size_t)r.len * sizeof(uint32_t));
            r.d[0] = a_in->d[i];
            r.len++;
        } else if (a_in->d[i] != 0) {
            bi_reserve(&r, 1);
            r.d[0] = a_in->d[i];
            r.len = 1;
        }
        if (bi_cmp_abs(&r, b_in) < 0) { q.d[i] = 0; continue; }
        uint32_t lo = 1, hi = BI_BASE_U32 - 1;
        /* Tight initial bracket from top limbs */
        uint64_t r_top = r.d[r.len - 1];
        if (r.len > b_in->len) r_top = r_top * BI_BASE + r.d[r.len - 2];
        uint64_t b_top = b_in->d[b_in->len - 1];
        uint64_t est_hi = (r_top / b_top) + 1;
        uint64_t est_lo = r_top / (b_top + 1);
        if (est_lo > 1 && est_lo < BI_BASE) lo = (uint32_t)est_lo;
        if (est_hi < hi) hi = (uint32_t)est_hi;
        while (lo < hi) {
            uint32_t mid = lo + (hi - lo + 1) / 2;
            bi_mul_u32(&prod, b_in, mid);
            if (bi_cmp_abs(&prod, &r) <= 0) lo = mid;
            else hi = mid - 1;
        }
        q.d[i] = lo;
        bi_mul_u32(&prod, b_in, lo);
        bi_sub_abs(&r, &r, &prod);
    }
    bi_norm(&q);
    bi_norm(&r);
    if (q_out) bi_copy(q_out, &q);
    if (r_out) bi_copy(r_out, &r);
    bi_free(&q); bi_free(&r); bi_free(&prod);
}

static void bi_gcd(BigInt *out, const BigInt *a_in, const BigInt *b_in) {
    BigInt a, b, r;
    bi_init(&a); bi_init(&b); bi_init(&r);
    bi_copy(&a, a_in); a.neg = 0;
    bi_copy(&b, b_in); b.neg = 0;
    while (!bi_is_zero(&b)) {
        bi_divmod_abs(NULL, &r, &a, &b);
        bi_copy(&a, &b);
        bi_copy(&b, &r);
    }
    bi_copy(out, &a);
    bi_free(&a); bi_free(&b); bi_free(&r);
}

typedef struct {
    BigInt n;
    BigInt d; /* always > 0 */
} BigRat;

static void br_init(BigRat *r) { bi_init(&r->n); bi_init(&r->d); bi_set_i64(&r->d, 1); }
static void br_free(BigRat *r) { bi_free(&r->n); bi_free(&r->d); }
static void br_copy(BigRat *dst, const BigRat *src) { bi_copy(&dst->n, &src->n); bi_copy(&dst->d, &src->d); }

static void br_reduce(BigRat *r) {
    if (bi_is_zero(&r->n)) { bi_set_i64(&r->d, 1); return; }
    if (r->d.neg) { r->d.neg = 0; r->n.neg = !r->n.neg; }
    BigInt g, nn, nd;
    bi_init(&g); bi_init(&nn); bi_init(&nd);
    bi_gcd(&g, &r->n, &r->d);
    if (!(g.len == 1 && g.d[0] == 1)) {
        int sgn = r->n.neg;
        bi_divmod_abs(&nn, NULL, &r->n, &g);
        bi_divmod_abs(&nd, NULL, &r->d, &g);
        nn.neg = sgn;
        bi_copy(&r->n, &nn);
        bi_copy(&r->d, &nd);
    }
    bi_free(&g); bi_free(&nn); bi_free(&nd);
}

static int br_parse(BigRat *r, const char *s) {
    const char *sl = strchr(s, '/');
    if (!sl) {
        if (!bi_from_dec(&r->n, s, 1)) return 0;
        bi_set_i64(&r->d, 1);
        return 1;
    }
    size_t nlen = (size_t)(sl - s);
    char *nbuf = (char *)malloc(nlen + 1);
    if (!nbuf) exit(2);
    memcpy(nbuf, s, nlen);
    nbuf[nlen] = '\0';
    int ok = bi_from_dec(&r->n, nbuf, 1) && bi_from_dec(&r->d, sl + 1, 0) && !bi_is_zero(&r->d);
    free(nbuf);
    if (ok) br_reduce(r);
    return ok;
}

static int br_cmp(const BigRat *a, const BigRat *b) {
    BigInt lhs, rhs;
    bi_init(&lhs); bi_init(&rhs);
    bi_mul(&lhs, &a->n, &b->d);
    bi_mul(&rhs, &b->n, &a->d);
    int c = bi_cmp(&lhs, &rhs);
    bi_free(&lhs); bi_free(&rhs);
    return c;
}

static void br_set_i64(BigRat *r, int64_t n, int64_t d) {
    bi_set_i64(&r->n, n);
    bi_set_i64(&r->d, d);
    br_reduce(r);
}

static void br_add(BigRat *out, const BigRat *a, const BigRat *b) {
    BigInt t1, t2, nd;
    bi_init(&t1); bi_init(&t2); bi_init(&nd);
    bi_mul(&t1, &a->n, &b->d);
    bi_mul(&t2, &b->n, &a->d);
    bi_add(&t1, &t1, &t2);
    bi_mul(&nd, &a->d, &b->d);
    bi_copy(&out->n, &t1);
    bi_copy(&out->d, &nd);
    br_reduce(out);
    bi_free(&t1); bi_free(&t2); bi_free(&nd);
}

static void br_sub(BigRat *out, const BigRat *a, const BigRat *b) {
    BigRat nb; br_init(&nb); br_copy(&nb, b);
    if (!bi_is_zero(&nb.n)) nb.n.neg = !nb.n.neg;
    br_add(out, a, &nb);
    br_free(&nb);
}

static void br_mul(BigRat *out, const BigRat *a, const BigRat *b) {
    BigInt nn, nd;
    bi_init(&nn); bi_init(&nd);
    bi_mul(&nn, &a->n, &b->n);
    bi_mul(&nd, &a->d, &b->d);
    bi_copy(&out->n, &nn);
    bi_copy(&out->d, &nd);
    br_reduce(out);
    bi_free(&nn); bi_free(&nd);
}

static void br_div(BigRat *out, const BigRat *a, const BigRat *b) {
    BigInt nn, nd;
    bi_init(&nn); bi_init(&nd);
    bi_mul(&nn, &a->n, &b->d);
    bi_mul(&nd, &a->d, &b->n);
    bi_copy(&out->n, &nn);
    bi_copy(&out->d, &nd);
    br_reduce(out);
    bi_free(&nn); bi_free(&nd);
}

static void br_print_dec(const BigRat *r, int digits) {
    BigRat a; br_init(&a); br_copy(&a, r);
    if (a.n.neg) { putchar('-'); a.n.neg = 0; }
    BigInt q, rem, ten;
    bi_init(&q); bi_init(&rem); bi_init(&ten);
    bi_divmod_abs(&q, &rem, &a.n, &a.d);
    if (q.len == 0) putchar('0');
    else {
        printf("%u", q.d[q.len - 1]);
        for (int i = q.len - 2; i >= 0; --i) printf("%09u", q.d[i]);
    }
    putchar('.');
    for (int i = 0; i < digits; ++i) {
        bi_mul_u32(&rem, &rem, 10U);
        bi_divmod_abs(&q, &rem, &rem, &a.d);
        putchar('0' + (q.len ? (int)q.d[0] : 0));
    }
    bi_free(&q); bi_free(&rem); bi_free(&ten); br_free(&a);
}

/* =========================================================================
 * 2. Minimal Zero-Dependency JSON Parser
 * ========================================================================= */

typedef enum { J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ } JType;

typedef struct JVal JVal;
struct JVal {
    JType type;
    int bval;
    char *sval;   /* string or raw numeric text */
    JVal **items; /* array elements or object values */
    char **keys;  /* object keys */
    int len;
    int cap;
};

static JVal *j_new(JType t) {
    JVal *v = (JVal *)calloc(1, sizeof(JVal));
    if (!v) exit(2);
    v->type = t;
    return v;
}

static void j_free(JVal *v) {
    if (!v) return;
    free(v->sval);
    for (int i = 0; i < v->len; ++i) {
        if (v->keys) free(v->keys[i]);
        j_free(v->items[i]);
    }
    free(v->items);
    free(v->keys);
    free(v);
}

static JVal *j_obj_get(const JVal *obj, const char *key) {
    if (!obj || obj->type != J_OBJ) return NULL;
    for (int i = 0; i < obj->len; ++i) {
        if (strcmp(obj->keys[i], key) == 0) return obj->items[i];
    }
    return NULL;
}

typedef struct { const char *s; size_t p; size_t n; } JParser;

static void jp_ws(JParser *jp) {
    while (jp->p < jp->n && (jp->s[jp->p] == ' ' || jp->s[jp->p] == '\t' ||
                             jp->s[jp->p] == '\n' || jp->s[jp->p] == '\r')) {
        jp->p++;
    }
}

static char *jp_str(JParser *jp) {
    jp_ws(jp);
    if (jp->p >= jp->n || jp->s[jp->p] != '"') return NULL;
    jp->p++;
    size_t start = jp->p;
    while (jp->p < jp->n && jp->s[jp->p] != '"') {
        if (jp->s[jp->p] == '\\') jp->p++;
        jp->p++;
    }
    if (jp->p >= jp->n) return NULL;
    size_t len = jp->p - start;
    char *out = (char *)malloc(len + 1);
    if (!out) exit(2);
    memcpy(out, jp->s + start, len);
    out[len] = '\0';
    jp->p++;
    return out;
}

static JVal *jp_val(JParser *jp);

static JVal *jp_arr(JParser *jp) {
    jp->p++; /* '[' */
    JVal *a = j_new(J_ARR);
    jp_ws(jp);
    if (jp->p < jp->n && jp->s[jp->p] == ']') { jp->p++; return a; }
    while (1) {
        JVal *el = jp_val(jp);
        if (!el) { j_free(a); return NULL; }
        if (a->len == a->cap) {
            a->cap = a->cap ? a->cap * 2 : 8;
            a->items = (JVal **)realloc(a->items, (size_t)a->cap * sizeof(JVal *));
            if (!a->items) exit(2);
        }
        a->items[a->len++] = el;
        jp_ws(jp);
        if (jp->p < jp->n && jp->s[jp->p] == ',') { jp->p++; continue; }
        if (jp->p < jp->n && jp->s[jp->p] == ']') { jp->p++; return a; }
        j_free(a);
        return NULL;
    }
}

static JVal *jp_obj(JParser *jp) {
    jp->p++; /* '{' */
    JVal *o = j_new(J_OBJ);
    jp_ws(jp);
    if (jp->p < jp->n && jp->s[jp->p] == '}') { jp->p++; return o; }
    while (1) {
        char *k = jp_str(jp);
        if (!k) { j_free(o); return NULL; }
        jp_ws(jp);
        if (jp->p >= jp->n || jp->s[jp->p] != ':') { free(k); j_free(o); return NULL; }
        jp->p++;
        JVal *v = jp_val(jp);
        if (!v) { free(k); j_free(o); return NULL; }
        if (o->len == o->cap) {
            o->cap = o->cap ? o->cap * 2 : 8;
            o->keys = (char **)realloc(o->keys, (size_t)o->cap * sizeof(char *));
            o->items = (JVal **)realloc(o->items, (size_t)o->cap * sizeof(JVal *));
            if (!o->keys || !o->items) exit(2);
        }
        o->keys[o->len] = k;
        o->items[o->len] = v;
        o->len++;
        jp_ws(jp);
        if (jp->p < jp->n && jp->s[jp->p] == ',') { jp->p++; continue; }
        if (jp->p < jp->n && jp->s[jp->p] == '}') { jp->p++; return o; }
        j_free(o);
        return NULL;
    }
}

static JVal *jp_val(JParser *jp) {
    jp_ws(jp);
    if (jp->p >= jp->n) return NULL;
    char c = jp->s[jp->p];
    if (c == '{') return jp_obj(jp);
    if (c == '[') return jp_arr(jp);
    if (c == '"') {
        JVal *v = j_new(J_STR);
        v->sval = jp_str(jp);
        if (!v->sval) { j_free(v); return NULL; }
        return v;
    }
    if (c == 't' && jp->p + 4 <= jp->n && memcmp(jp->s + jp->p, "true", 4) == 0) {
        jp->p += 4; JVal *v = j_new(J_BOOL); v->bval = 1; return v;
    }
    if (c == 'f' && jp->p + 5 <= jp->n && memcmp(jp->s + jp->p, "false", 5) == 0) {
        jp->p += 5; JVal *v = j_new(J_BOOL); v->bval = 0; return v;
    }
    if (c == 'n' && jp->p + 4 <= jp->n && memcmp(jp->s + jp->p, "null", 4) == 0) {
        jp->p += 4; return j_new(J_NULL);
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
        size_t start = jp->p;
        if (jp->s[jp->p] == '-') jp->p++;
        while (jp->p < jp->n && (isdigit((unsigned char)jp->s[jp->p]) ||
               jp->s[jp->p] == '.' || jp->s[jp->p] == 'e' || jp->s[jp->p] == 'E' ||
               jp->s[jp->p] == '+' || jp->s[jp->p] == '-')) {
            jp->p++;
        }
        size_t len = jp->p - start;
        JVal *v = j_new(J_NUM);
        v->sval = (char *)malloc(len + 1);
        if (!v->sval) exit(2);
        memcpy(v->sval, jp->s + start, len);
        v->sval[len] = '\0';
        return v;
    }
    return NULL;
}

/* =========================================================================
 * 3. 256-bit GF(2) Linear Algebra & Clean-Room Diagram("kl") Engine
 * ========================================================================= */

typedef struct { uint64_t w[4]; } bv256_t;

static bv256_t bv_zero(void) { bv256_t z = {{0, 0, 0, 0}}; return z; }
static int bv_is_zero(bv256_t a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0; }
static int bv_eq(bv256_t a, bv256_t b) {
    return a.w[0] == b.w[0] && a.w[1] == b.w[1] && a.w[2] == b.w[2] && a.w[3] == b.w[3];
}
static bv256_t bv_xor(bv256_t a, bv256_t b) {
    bv256_t r = {{a.w[0]^b.w[0], a.w[1]^b.w[1], a.w[2]^b.w[2], a.w[3]^b.w[3]}};
    return r;
}
static bv256_t bv_or(bv256_t a, bv256_t b) {
    bv256_t r = {{a.w[0]|b.w[0], a.w[1]|b.w[1], a.w[2]|b.w[2], a.w[3]|b.w[3]}};
    return r;
}
static bv256_t bv_and(bv256_t a, bv256_t b) {
    bv256_t r = {{a.w[0]&b.w[0], a.w[1]&b.w[1], a.w[2]&b.w[2], a.w[3]&b.w[3]}};
    return r;
}
static bv256_t bv_not(bv256_t a) {
    bv256_t r = {{~a.w[0], ~a.w[1], ~a.w[2], ~a.w[3]}};
    return r;
}
static int bv_bit(bv256_t a, int i) {
    if (i < 0 || i >= 256) return 0;
    return (int)((a.w[i >> 6] >> (i & 63)) & 1ULL);
}
static bv256_t bv_set_bit(bv256_t a, int i) {
    if (i >= 0 && i < 256) a.w[i >> 6] |= (1ULL << (i & 63));
    return a;
}
static bv256_t bv_one_bit(int i) { return bv_set_bit(bv_zero(), i); }

static int bv_bitlen(bv256_t a) {
    for (int k = 3; k >= 0; --k) {
        if (a.w[k]) {
            uint64_t v = a.w[k];
            int b = 0;
            while (v) { v >>= 1; b++; }
            return k * 64 + b;
        }
    }
    return 0;
}

static int bv_popcount(bv256_t a) {
    int c = 0;
    for (int k = 0; k < 4; ++k) {
        uint64_t v = a.w[k];
        while (v) { v &= (v - 1); c++; }
    }
    return c;
}

static bv256_t bv_shl(bv256_t a, int s) {
    if (s <= 0) return a;
    if (s >= 256) return bv_zero();
    bv256_t r = bv_zero();
    int ws = s >> 6, bs = s & 63;
    for (int i = 3; i >= ws; --i) {
        r.w[i] = a.w[i - ws] << bs;
        if (bs > 0 && i - ws - 1 >= 0) r.w[i] |= a.w[i - ws - 1] >> (64 - bs);
    }
    return r;
}

/* Parse unsigned decimal string into 256-bit vector; returns 0 on overflow/bad char */
static int bv_from_dec(bv256_t *out, const char *s) {
    *out = bv_zero();
    if (!s || !*s) return 0;
    for (const char *p = s; *p; ++p) {
        if (*p < '0' || *p > '9') return 0;
        uint64_t carry = (uint64_t)(*p - '0');
        for (int k = 0; k < 4; ++k) {
            /* multiply 64-bit word by 10 + carry using 32-bit halves (strict C99, no __int128) */
            uint64_t lo = (out->w[k] & 0xFFFFFFFFULL) * 10ULL + carry;
            uint64_t hi = (out->w[k] >> 32) * 10ULL + (lo >> 32);
            out->w[k] = (lo & 0xFFFFFFFFULL) | ((hi & 0xFFFFFFFFULL) << 32);
            carry = hi >> 32;
        }
        if (carry != 0) return 0; /* >= 2^256 */
    }
    return 1;
}

typedef struct {
    bv256_t r[256];
    int n;
} Space256;

static bv256_t reduce_vec(bv256_t v, const Space256 *w) {
    for (int i = 0; i < w->n; ++i) {
        int piv = bv_bitlen(w->r[i]) - 1;
        if (piv >= 0 && bv_bit(v, piv)) v = bv_xor(v, w->r[i]);
    }
    return v;
}

static Space256 make_space(const bv256_t *rows, int nrows) {
    bv256_t basis[256];
    int has[256];
    memset(has, 0, sizeof(has));
    for (int idx = 0; idx < nrows; ++idx) {
        bv256_t v = rows[idx];
        for (int k = 255; k >= 0; --k) {
            if (has[k] && bv_bit(v, k)) v = bv_xor(v, basis[k]);
        }
        if (!bv_is_zero(v)) {
            int k = bv_bitlen(v) - 1;
            for (int i = 0; i < 256; ++i) {
                if (has[i] && bv_bit(basis[i], k)) basis[i] = bv_xor(basis[i], v);
            }
            basis[k] = v;
            has[k] = 1;
        }
    }
    Space256 sp;
    sp.n = 0;
    for (int k = 255; k >= 0; --k) {
        if (has[k]) sp.r[sp.n++] = basis[k];
    }
    return sp;
}

static Space256 join_vec(const Space256 *w, bv256_t v) {
    bv256_t tmp[257];
    for (int i = 0; i < w->n; ++i) tmp[i] = w->r[i];
    tmp[w->n] = v;
    return make_space(tmp, w->n + 1);
}

static Space256 join_spaces(const Space256 *a, const Space256 *b) {
    bv256_t tmp[512];
    int k = 0;
    for (int i = 0; i < a->n; ++i) tmp[k++] = a->r[i];
    for (int i = 0; i < b->n; ++i) tmp[k++] = b->r[i];
    return make_space(tmp, k);
}

static bv256_t supp_space(const Space256 *w) {
    bv256_t s = bv_zero();
    for (int i = 0; i < w->n; ++i) s = bv_or(s, w->r[i]);
    return s;
}

static int parts_space(const Space256 *w, bv256_t *blocks) {
    int nb = 0;
    for (int i = 0; i < w->n; ++i) {
        bv256_t blk = w->r[i];
        int out = 0;
        for (int j = 0; j < nb; ++j) {
            if (!bv_is_zero(bv_and(blocks[j], w->r[i]))) blk = bv_or(blk, blocks[j]);
            else blocks[out++] = blocks[j];
        }
        blocks[out++] = blk;
        nb = out;
    }
    return nb;
}

static Space256 intersection_space(const Space256 *w, const Space256 *z) {
    bv256_t piv_b[256], piv_a[256];
    int has[256];
    memset(has, 0, sizeof(has));
    bv256_t common[256];
    int nc = 0;
    for (int i = 0; i < w->n; ++i) {
        bv256_t a = w->r[i];
        bv256_t b = reduce_vec(a, z);
        int inserted = 0;
        while (!bv_is_zero(b)) {
            int k = bv_bitlen(b) - 1;
            if (!has[k]) {
                piv_b[k] = b; piv_a[k] = a; has[k] = 1;
                inserted = 1;
                break;
            }
            b = bv_xor(b, piv_b[k]);
            a = bv_xor(a, piv_a[k]);
        }
        if (!inserted) common[nc++] = a;
    }
    return make_space(common, nc);
}

static Space256 orth_space(const Space256 *w, int n) {
    int is_piv[256];
    memset(is_piv, 0, sizeof(is_piv));
    for (int i = 0; i < w->n; ++i) is_piv[bv_bitlen(w->r[i]) - 1] = 1;
    bv256_t rows[256];
    int nr = 0;
    for (int j = 0; j < n; ++j) {
        if (is_piv[j]) continue;
        bv256_t v = bv_one_bit(j);
        for (int i = 0; i < w->n; ++i) {
            if (bv_bit(w->r[i], j)) v = bv_set_bit(v, bv_bitlen(w->r[i]) - 1);
        }
        rows[nr++] = v;
    }
    return make_space(rows, nr);
}

static bv256_t remap_vec(bv256_t v, const int *ii, int n) {
    bv256_t out = bv_zero();
    for (int j = 0; j < n; ++j) {
        if (bv_bit(v, ii[j])) out = bv_set_bit(out, j);
    }
    return out;
}

typedef struct { Space256 w; bv256_t v; } Flag256;

static int make_flag(Flag256 *out, const Space256 *w_in, bv256_t v_in) {
    bv256_t v = reduce_vec(v_in, w_in);
    if (bv_is_zero(v)) return 0;
    bv256_t blocks[256];
    int nb = parts_space(w_in, blocks);
    bv256_t keep = v;
    for (int i = 0; i < nb; ++i) {
        if (!bv_is_zero(bv_and(blocks[i], v))) keep = bv_or(keep, blocks[i]);
    }
    out->w.n = 0;
    for (int i = 0; i < w_in->n; ++i) {
        if (!bv_is_zero(bv_and(w_in->r[i], keep))) out->w.r[out->w.n++] = w_in->r[i];
    }
    out->v = v;
    return 1;
}

static int flag_is_raw(const Flag256 *f) {
    return f->w.n == 0 && bv_popcount(f->v) <= 1;
}

static int flag_width(const Flag256 *f) {
    return bv_bitlen(bv_or(supp_space(&f->w), f->v));
}

static Flag256 shift_flag(const Flag256 *f, int n) {
    Flag256 r;
    r.w.n = f->w.n;
    for (int i = 0; i < f->w.n; ++i) r.w.r[i] = bv_shl(f->w.r[i], n);
    r.v = bv_shl(f->v, n);
    return r;
}

/* =========================================================================
 * 4. Canonical Key Serialization (`compact_key`) & Symbol Table
 * ========================================================================= */

typedef struct {
    char *s;
    size_t len;
    size_t cap;
} StrBuf;

static void sb_init(StrBuf *b) { b->s = NULL; b->len = 0; b->cap = 0; }
static void sb_free(StrBuf *b) { free(b->s); b->s = NULL; b->len = 0; b->cap = 0; }
static void sb_app(StrBuf *b, const char *t, size_t n) {
    if (b->len + n + 1 > b->cap) {
        size_t nc = b->cap ? b->cap * 2 : 128;
        while (nc < b->len + n + 1) nc *= 2;
        b->s = (char *)realloc(b->s, nc);
        if (!b->s) exit(2);
        b->cap = nc;
    }
    memcpy(b->s + b->len, t, n);
    b->len += n;
    b->s[b->len] = '\0';
}
static void sb_puts(StrBuf *b, const char *t) { sb_app(b, t, strlen(t)); }
static void sb_puti(StrBuf *b, int x) {
    char tmp[32];
    int k = snprintf(tmp, sizeof(tmp), "%d", x);
    sb_app(b, tmp, (size_t)k);
}

static int cmp_str_ptr(const void *a, const void *b) {
    const char *sa = *(const char * const *)a;
    const char *sb = *(const char * const *)b;
    return strcmp(sa, sb);
}

/* Canonical basis_histogram over GF(2)^r (r <= 4, order <= 16), matching Python's walk((0,)) */
typedef struct {
    int k;
    int order;
    int counts[16][64]; /* counts[vec][color_idx] */
    int best[16][64];
    int has_best;
} HistCtx;

static int cmp_vec_row(const int *a, const int *b, int k) {
    for (int i = 0; i < k; ++i) {
        if (a[i] != b[i]) return (a[i] < b[i]) ? -1 : 1;
    }
    return 0;
}

static int cmp_hist_seq(const HistCtx *hc, const int *seq) {
    for (int i = 0; i < hc->order; ++i) {
        int c = cmp_vec_row(hc->counts[seq[i]], hc->best[i], hc->k);
        if (c != 0) return c;
    }
    return 0;
}

static void hist_walk(HistCtx *hc, int *seq, int slen) {
    if (slen == hc->order) {
        if (!hc->has_best || cmp_hist_seq(hc, seq) > 0) {
            for (int i = 0; i < hc->order; ++i)
                memcpy(hc->best[i], hc->counts[seq[i]], (size_t)hc->k * sizeof(int));
            hc->has_best = 1;
        }
        return;
    }
    int in_seq[16];
    memset(in_seq, 0, sizeof(in_seq));
    for (int i = 0; i < slen; ++i) in_seq[seq[i]] = 1;

    int best_z[16], nbz = 0;
    for (int z = 1; z < hc->order; ++z) {
        if (in_seq[z]) continue;
        if (nbz == 0) { best_z[nbz++] = z; continue; }
        int cmp = 0;
        for (int i = 0; i < slen; ++i) {
            cmp = cmp_vec_row(hc->counts[z ^ seq[i]], hc->counts[best_z[0] ^ seq[i]], hc->k);
            if (cmp != 0) break;
        }
        if (cmp > 0) { nbz = 0; best_z[nbz++] = z; }
        else if (cmp == 0) { best_z[nbz++] = z; }
    }
    int next_seq[16];
    memcpy(next_seq, seq, (size_t)slen * sizeof(int));
    for (int bi = 0; bi < nbz; ++bi) {
        int z = best_z[bi];
        for (int i = 0; i < slen; ++i) next_seq[slen + i] = z ^ seq[i];
        hist_walk(hc, next_seq, slen * 2);
    }
}

static void compact_key_str(StrBuf *out, const Space256 *W, char **bits, int n) {
    int dual = (2 * W->n > n);
    Space256 cols = dual ? orth_space(W, n) : *W;
    int r = cols.n;
    if (r >= 5) {
        for (int s_idx = 0; s_idx < 2; ++s_idx) {
            const char *side = (s_idx == 0) ? "parallel" : "series";
            Space256 code = (s_idx == 0) ? *W : orth_space(W, n);
            /* Group columns by exact vector signature across code.n rows */
            int grp_id[256];
            int grp_rep[256];
            int grp_sz[256];
            bv256_t grp_sig[256];
            int ng = 0;
            for (int i = 0; i < n; ++i) {
                bv256_t sig = bv_zero();
                for (int j = 0; j < code.n; ++j) {
                    if (bv_bit(code.r[j], i)) sig = bv_set_bit(sig, j);
                }
                int found = -1;
                for (int g = 0; g < ng; ++g) {
                    if (bv_eq(grp_sig[g], sig)) { found = g; break; }
                }
                if (found < 0) {
                    found = ng++;
                    grp_sig[found] = sig;
                    grp_rep[found] = i;
                    grp_sz[found] = 0;
                }
                grp_id[i] = found;
                grp_sz[found]++;
            }
            if (ng == n) continue; /* all groups size 1 */
            /* Collapse! */
            bv256_t remapped[256];
            for (int j = 0; j < code.n; ++j) remapped[j] = remap_vec(code.r[j], grp_rep, ng);
            Space256 small = make_space(remapped, code.n);
            if (s_idx == 1) small = orth_space(&small, ng);
            char *labels[256];
            for (int g = 0; g < ng; ++g) {
                if (grp_sz[g] == 1) {
                    labels[g] = (char *)malloc(strlen(bits[grp_rep[g]]) + 1);
                    strcpy(labels[g], bits[grp_rep[g]]);
                } else {
                    char *members[256];
                    int nm = 0;
                    for (int i = 0; i < n; ++i) if (grp_id[i] == g) members[nm++] = bits[i];
                    qsort(members, (size_t)nm, sizeof(char *), cmp_str_ptr);
                    StrBuf lb; sb_init(&lb);
                    sb_puts(&lb, "("); sb_puts(&lb, side); sb_puts(&lb, ":[");
                    for (int m = 0; m < nm; ++m) {
                        if (m) sb_puts(&lb, ",");
                        sb_puts(&lb, members[m]);
                    }
                    sb_puts(&lb, "])");
                    labels[g] = lb.s;
                }
            }
            sb_puts(out, "C("); sb_puti(out, n); sb_puts(out, ","); sb_puts(out, side); sb_puts(out, ",");
            compact_key_str(out, &small, labels, ng);
            sb_puts(out, ")");
            for (int g = 0; g < ng; ++g) free(labels[g]);
            return;
        }
        /* Fallback label */
        sb_puts(out, "L(");
        for (int i = 0; i < n; ++i) { if (i) sb_puts(out, ","); sb_puts(out, bits[i]); }
        sb_puts(out, ";");
        for (int i = 0; i < W->n; ++i) {
            char hx[70];
            snprintf(hx, sizeof(hx), "%llx:%llx:%llx:%llx,",
                     (unsigned long long)W->r[i].w[3], (unsigned long long)W->r[i].w[2],
                     (unsigned long long)W->r[i].w[1], (unsigned long long)W->r[i].w[0]);
            sb_puts(out, hx);
        }
        sb_puts(out, ")");
        return;
    }
    /* r <= 4: palette + basis_histogram */
    char *pal[256];
    int np = 0;
    for (int i = 0; i < n; ++i) {
        int found = 0;
        for (int p = 0; p < np; ++p) if (strcmp(pal[p], bits[i]) == 0) { found = 1; break; }
        if (!found) pal[np++] = bits[i];
    }
    qsort(pal, (size_t)np, sizeof(char *), cmp_str_ptr);
    if (np > 64) { fprintf(stderr, "Palette > 64\n"); exit(2); }
    HistCtx hc;
    memset(&hc, 0, sizeof(hc));
    hc.k = np;
    hc.order = 1 << r;
    for (int j = 0; j < n; ++j) {
        int v = 0;
        for (int i = 0; i < r; ++i) if (bv_bit(cols.r[i], j)) v |= (1 << i);
        int ci = 0;
        while (strcmp(pal[ci], bits[j]) != 0) ci++;
        hc.counts[v][ci]++;
    }
    int seq0[16] = {0};
    hist_walk(&hc, seq0, 1);

    sb_puts(out, "K("); sb_puti(out, n); sb_puts(out, ","); sb_puti(out, dual);
    sb_puts(out, ","); sb_puti(out, r); sb_puts(out, ",[");
    for (int p = 0; p < np; ++p) { if (p) sb_puts(out, ","); sb_puts(out, pal[p]); }
    sb_puts(out, "],[");
    for (int i = 0; i < hc.order; ++i) {
        for (int p = 0; p < np; ++p) {
            if (i || p) sb_puts(out, ",");
            sb_puti(out, hc.best[i][p]);
        }
    }
    sb_puts(out, "])");
}

/* Hash table mapping symbol string -> int ID (1..N); -1 is reserved for goal */
#define SYM_BUCKETS 16384

typedef struct SymEntry {
    char *key;
    int id;
    struct SymEntry *next;
} SymEntry;

typedef struct {
    SymEntry *buckets[SYM_BUCKETS];
    int next_id;
    BigRat kl_cap;
    int is_kl; /* 1 for kl, 0 for child outer inside lift_ineq */
    int max_bit_seen;
} DiagKL;

static uint32_t fnv1a(const char *s) {
    uint32_t h = 2166136261U;
    while (*s) { h ^= (uint8_t)*s++; h *= 16777619U; }
    return h;
}

static void diag_init(DiagKL *d, int is_kl) {
    memset(d->buckets, 0, sizeof(d->buckets));
    d->next_id = 1;
    br_init(&d->kl_cap);
    d->is_kl = is_kl;
    d->max_bit_seen = 0;
}

static void diag_free(DiagKL *d) {
    for (int i = 0; i < SYM_BUCKETS; ++i) {
        SymEntry *e = d->buckets[i];
        while (e) { SymEntry *nx = e->next; free(e->key); free(e); e = nx; }
        d->buckets[i] = NULL;
    }
    br_free(&d->kl_cap);
}

static int diag_var(DiagKL *d, const char *key) {
    uint32_t h = fnv1a(key) & (SYM_BUCKETS - 1);
    for (SymEntry *e = d->buckets[h]; e; e = e->next) {
        if (strcmp(e->key, key) == 0) return e->id;
    }
    SymEntry *ne = (SymEntry *)malloc(sizeof(SymEntry));
    if (!ne) exit(2);
    ne->key = (char *)malloc(strlen(key) + 1);
    strcpy(ne->key, key);
    ne->id = d->next_id++;
    ne->next = d->buckets[h];
    d->buckets[h] = ne;
    return ne->id;
}

/* Sparse linear combination over symbol IDs with exact BigRat coefficients */
typedef struct {
    int *ids;
    BigRat *vals;
    int len;
    int cap;
} LinVec;

static void lv_init(LinVec *v) { v->ids = NULL; v->vals = NULL; v->len = 0; v->cap = 0; }
static void lv_free(LinVec *v) {
    for (int i = 0; i < v->len; ++i) br_free(&v->vals[i]);
    free(v->ids); free(v->vals);
    v->ids = NULL; v->vals = NULL; v->len = 0; v->cap = 0;
}

static void lv_add_term(LinVec *v, int id, const BigRat *coeff) {
    if (bi_is_zero(&coeff->n)) return;
    for (int i = 0; i < v->len; ++i) {
        if (v->ids[i] == id) {
            br_add(&v->vals[i], &v->vals[i], coeff);
            if (bi_is_zero(&v->vals[i].n)) {
                br_free(&v->vals[i]);
                v->len--;
                if (i < v->len) { v->ids[i] = v->ids[v->len]; v->vals[i] = v->vals[v->len]; }
            }
            return;
        }
    }
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->ids = (int *)realloc(v->ids, (size_t)v->cap * sizeof(int));
        v->vals = (BigRat *)realloc(v->vals, (size_t)v->cap * sizeof(BigRat));
        if (!v->ids || !v->vals) exit(2);
    }
    v->ids[v->len] = id;
    br_init(&v->vals[v->len]);
    br_copy(&v->vals[v->len], coeff);
    v->len++;
}

static void lv_axpy(LinVec *dst, const BigRat *scale, const LinVec *src) {
    if (bi_is_zero(&scale->n)) return;
    BigRat prod; br_init(&prod);
    for (int i = 0; i < src->len; ++i) {
        br_mul(&prod, scale, &src->vals[i]);
        lv_add_term(dst, src->ids[i], &prod);
    }
    br_free(&prod);
}

static void diag_H(DiagKL *d, LinVec *out, const Space256 *w, const BigRat *scale) {
    int bl = bv_bitlen(supp_space(w));
    if (bl > d->max_bit_seen) d->max_bit_seen = bl;
    bv256_t blocks[256];
    int nb = parts_space(w, blocks);
    for (int bi = 0; bi < nb; ++bi) {
        if (bv_popcount(blocks[bi]) <= 1) continue;
        Space256 z; z.n = 0;
        for (int i = 0; i < w->n; ++i) {
            if (!bv_is_zero(bv_and(w->r[i], blocks[bi]))) z.r[z.n++] = w->r[i];
        }
        bv256_t sz = supp_space(&z);
        int ii[256], nn = 0;
        for (int b = 0; b < 256; ++b) if (bv_bit(sz, b)) ii[nn++] = b;
        bv256_t rem[256];
        for (int i = 0; i < z.n; ++i) rem[i] = remap_vec(z.r[i], ii, nn);
        Space256 W = make_space(rem, z.n);
        char *bits[256];
        for (int i = 0; i < nn; ++i) bits[i] = (char *)"X";
        StrBuf sb; sb_init(&sb);
        sb_puts(&sb, "H:");
        compact_key_str(&sb, &W, bits, nn);
        int id = diag_var(d, sb.s);
        sb_free(&sb);
        lv_add_term(out, id, scale);
    }
}

static void diag_h(DiagKL *d, LinVec *out, const Flag256 *f, const BigRat *scale) {
    Space256 top = join_vec(&f->w, f->v);
    BigRat neg; br_init(&neg); br_copy(&neg, scale);
    if (!bi_is_zero(&neg.n)) neg.n.neg = !neg.n.neg;
    diag_H(d, out, &top, scale);
    diag_H(d, out, &f->w, &neg);
    br_free(&neg);
}

static int diag_R(DiagKL *d, LinVec *out, const Flag256 *f_in, const BigRat *scale) {
    Flag256 f;
    if (!make_flag(&f, &f_in->w, f_in->v)) return 0;
    int bl = flag_width(&f);
    if (bl > d->max_bit_seen) d->max_bit_seen = bl;
    if (f.w.n == 0 && bv_popcount(f.v) == 1) return 1;
    bv256_t enc_rows[257];
    for (int i = 0; i < f.w.n; ++i) enc_rows[i] = bv_shl(f.w.r[i], 1);
    enc_rows[f.w.n] = bv_or(bv_shl(f.v, 1), bv_one_bit(0));
    Space256 enc = make_space(enc_rows, f.w.n + 1);
    bv256_t se = supp_space(&enc);
    int ii[256], nn = 0;
    for (int b = 0; b < 256; ++b) if (bv_bit(se, b)) ii[nn++] = b;
    bv256_t rem[256];
    for (int i = 0; i < enc.n; ++i) rem[i] = remap_vec(enc.r[i], ii, nn);
    Space256 W = make_space(rem, enc.n);
    char *bits[256];
    for (int i = 0; i < nn; ++i) bits[i] = (ii[i] == 0) ? (char *)"C" : (char *)"X";
    StrBuf sb; sb_init(&sb);
    sb_puts(&sb, "R:");
    compact_key_str(&sb, &W, bits, nn);
    int id = diag_var(d, sb.s);
    sb_free(&sb);
    lv_add_term(out, id, scale);
    return 1;
}

static int diag_cost(DiagKL *d, LinVec *out, const Flag256 *f, const BigRat *scale) {
    BigRat two; br_init(&two); br_set_i64(&two, 2, 1);
    BigRat s2; br_init(&s2); br_mul(&s2, scale, &two);
    int ok = diag_R(d, out, f, &s2);
    diag_h(d, out, f, scale);
    br_free(&two); br_free(&s2);
    return ok;
}

static int diag_distance(DiagKL *d, LinVec *out, const Flag256 *f, const Flag256 *g, const BigRat *scale) {
    bv256_t sf = bv_or(supp_space(&f->w), f->v);
    bv256_t sg = bv_or(supp_space(&g->w), g->v);
    if (!bv_is_zero(bv_and(sf, sg))) return 0;
    Space256 base = join_spaces(&f->w, &g->w);
    Space256 top = join_vec(&base, bv_xor(f->v, g->v));
    BigRat neg, nhalf;
    br_init(&neg); br_copy(&neg, scale); if (!bi_is_zero(&neg.n)) neg.n.neg = !neg.n.neg;
    br_init(&nhalf); br_set_i64(&nhalf, -1, 2); br_mul(&nhalf, &nhalf, scale);
    diag_H(d, out, &top, scale);
    diag_H(d, out, &base, &neg);
    diag_h(d, out, f, &nhalf);
    diag_h(d, out, g, &nhalf);
    br_free(&neg); br_free(&nhalf);
    return 1;
}

/* JSON helpers for parsing spaces & flags */
static int j_to_bv(bv256_t *out, const JVal *v) {
    if (!v || v->type != J_NUM) return 0;
    return bv_from_dec(out, v->sval);
}

static int j_to_space(Space256 *out, const JVal *arr) {
    if (!arr || arr->type != J_ARR || arr->len > 256) return 0;
    bv256_t rows[256];
    for (int i = 0; i < arr->len; ++i) {
        if (!j_to_bv(&rows[i], arr->items[i])) return 0;
    }
    *out = make_space(rows, arr->len);
    return 1;
}

static int j_to_flag(Flag256 *out, const JVal *arr) {
    if (!arr || arr->type != J_ARR || arr->len != 2) return 0;
    Space256 w; bv256_t v;
    if (!j_to_space(&w, arr->items[0]) || !j_to_bv(&v, arr->items[1])) return 0;
    return make_flag(out, &w, v);
}

static Space256 restrict_space(const Space256 *w, bv256_t mask, int shorten) {
    if (shorten) {
        bv256_t basis[256]; int nb = 0;
        for (int i = 255; i >= 0; --i) if (bv_bit(mask, i)) basis[nb++] = bv_one_bit(i);
        Space256 bsp = make_space(basis, nb);
        return intersection_space(w, &bsp);
    }
    bv256_t rows[256];
    for (int i = 0; i < w->n; ++i) rows[i] = bv_and(w->r[i], mask);
    return make_space(rows, w->n);
}

static int diag_kl_row(DiagKL *d, LinVec *out, const JVal *name,
                       const BigRat *ab_a, const BigRat *ab_b, int n_curve) {
    if (!name || name->type != J_ARR || name->len < 1 || name->items[0]->type != J_STR) return 0;
    const char *tag = name->items[0]->sval;
    BigRat one, mone;
    br_init(&one); br_set_i64(&one, 1, 1);
    br_init(&mone); br_set_i64(&mone, -1, 1);
    int ok = 0;

    if (strcmp(tag, "klself_match") == 0 || strcmp(tag, "klself_mix") == 0) {
        if (bi_is_zero(&d->kl_cap.n) || d->kl_cap.n.neg) goto done;
        Flag256 f, g;
        if (name->len < 3 || !j_to_flag(&f, name->items[1]) || !j_to_flag(&g, name->items[2])) goto done;
        if (strcmp(tag, "klself_match") == 0) {
            if (f.w.n != g.w.n || !bv_eq(f.v, g.v)) goto done;
            for (int i = 0; i < f.w.n; ++i) if (!bv_eq(f.w.r[i], g.w.r[i])) goto done;
            if (flag_is_raw(&f)) goto done; /* Forbidden trivial self-match tautology */
            Flag256 fd = shift_flag(&f, flag_width(&f));
            if (!diag_distance(d, out, &f, &fd, &d->kl_cap)) goto done;
            if (!diag_cost(d, out, &f, &one)) goto done;
            lv_add_term(out, -1, &mone);
            ok = 1;
        } else {
            if (name->len != 4 || name->items[3]->type != J_STR) goto done;
            if (flag_is_raw(&f) && flag_is_raw(&g)) goto done; /* Forbidden raw-raw tautology */
            BigRat p, q, cp2, c2pq, cq2, two;
            br_init(&p); br_init(&q); br_init(&cp2); br_init(&c2pq); br_init(&cq2); br_init(&two);
            br_set_i64(&two, 2, 1);
            if (!br_parse(&p, name->items[3]->sval) || br_cmp(&p, &one) >= 0 || p.n.neg || bi_is_zero(&p.n)) {
                br_free(&p); br_free(&q); br_free(&cp2); br_free(&c2pq); br_free(&cq2); br_free(&two);
                goto done;
            }
            br_sub(&q, &one, &p);
            br_mul(&cp2, &p, &p); br_mul(&cp2, &cp2, &d->kl_cap);
            br_mul(&c2pq, &two, &p); br_mul(&c2pq, &c2pq, &q); br_mul(&c2pq, &c2pq, &d->kl_cap);
            br_mul(&cq2, &q, &q); br_mul(&cq2, &cq2, &d->kl_cap);
            Flag256 fd = shift_flag(&f, flag_width(&f));
            Flag256 gd = shift_flag(&g, flag_width(&g));
            ok = diag_cost(d, out, &f, &p) && diag_cost(d, out, &g, &q) &&
                 diag_distance(d, out, &f, &fd, &cp2) &&
                 diag_distance(d, out, &f, &g, &c2pq) &&
                 diag_distance(d, out, &g, &gd, &cq2);
            lv_add_term(out, -1, &mone);
            br_free(&p); br_free(&q); br_free(&cp2); br_free(&c2pq); br_free(&cq2); br_free(&two);
        }
    } else if (strcmp(tag, "klself_ensemble") == 0) {
        if (name->len != 2 || name->items[1]->type != J_ARR) goto done;
        const JVal *fam = name->items[1];
        if (fam->len < 1 || fam->len > 16) goto done;
        Flag256 fs[16]; BigRat ps[16];
        BigRat psum; br_init(&psum); br_set_i64(&psum, 0, 1);
        int any_nonraw = 0, pok = 1;
        for (int i = 0; i < fam->len; ++i) {
            br_init(&ps[i]);
            if (fam->items[i]->type != J_ARR || fam->items[i]->len != 2 ||
                !j_to_flag(&fs[i], fam->items[i]->items[0]) ||
                fam->items[i]->items[1]->type != J_STR ||
                !br_parse(&ps[i], fam->items[i]->items[1]->sval) ||
                ps[i].n.neg || bi_is_zero(&ps[i].n)) { pok = 0; break; }
            if (!flag_is_raw(&fs[i])) any_nonraw = 1;
            br_add(&psum, &psum, &ps[i]);
        }
        if (pok && any_nonraw && br_cmp(&psum, &one) == 0) {
            lv_add_term(out, -1, &mone);
            BigRat cpq; br_init(&cpq);
            ok = 1;
            for (int i = 0; i < fam->len && ok; ++i) {
                ok &= diag_cost(d, out, &fs[i], &ps[i]);
                int wi = flag_width(&fs[i]);
                for (int j = 0; j < fam->len && ok; ++j) {
                    br_mul(&cpq, &d->kl_cap, &ps[i]);
                    br_mul(&cpq, &cpq, &ps[j]);
                    Flag256 gj = shift_flag(&fs[j], wi);
                    ok &= diag_distance(d, out, &fs[i], &gj, &cpq);
                }
            }
            br_free(&cpq);
        }
        for (int i = 0; i < fam->len; ++i) br_free(&ps[i]);
        br_free(&psum);
    } else if (strcmp(tag, "cyc") == 0) {
        if (name->len != 5) goto done;
        Space256 w, k; bv256_t v;
        if (!j_to_space(&w, name->items[1]) || !j_to_bv(&v, name->items[2]) ||
            !j_to_space(&k, name->items[3]) || name->items[4]->type != J_NUM) goto done;
        int idx = atoi(name->items[4]->sval);
        if (idx < 0 || idx >= n_curve) goto done;
        if (w.n != k.n + 1 || bv_is_zero(reduce_vec(v, &w))) goto done;
        for (int i = 0; i < k.n; ++i) if (!bv_is_zero(reduce_vec(k.r[i], &w))) goto done;
        bv256_t b = bv_zero();
        for (int i = 0; i < w.n; ++i) if (!bv_is_zero(reduce_vec(w.r[i], &k))) { b = w.r[i]; break; }
        Space256 kv = join_vec(&k, v), kvb = join_vec(&k, bv_xor(v, b)), wv = join_vec(&w, v);
        LinVec lx, ls; lv_init(&lx); lv_init(&ls);
        diag_H(d, &lx, &kv, &one); diag_H(d, &lx, &kvb, &one);
        diag_H(d, &lx, &wv, &mone); diag_H(d, &lx, &k, &mone);
        BigRat two, mtwo; br_init(&two); br_set_i64(&two, 2, 1); br_init(&mtwo); br_set_i64(&mtwo, -2, 1);
        diag_H(d, &ls, &w, &two); diag_H(d, &ls, &kv, &one); diag_H(d, &ls, &kvb, &one);
        diag_H(d, &ls, &wv, &mtwo); diag_H(d, &ls, &k, &mtwo);
        lv_axpy(out, &ab_a[idx], &lx);
        lv_axpy(out, &ab_b[idx], &ls);
        Flag256 f = {w, v};
        ok = diag_cost(d, out, &f, &one);
        lv_add_term(out, -1, &mone);
        lv_free(&lx); lv_free(&ls); br_free(&two); br_free(&mtwo);
    } else if (strcmp(tag, "sub") == 0) {
        if (name->len != 3) goto done;
        Space256 w, z;
        if (!j_to_space(&w, name->items[1]) || !j_to_space(&z, name->items[2])) goto done;
        Space256 inter = intersection_space(&w, &z);
        Space256 uni = join_spaces(&w, &z);
        diag_H(d, out, &w, &one); diag_H(d, out, &z, &one);
        diag_H(d, out, &inter, &mone); diag_H(d, out, &uni, &mone);
        ok = 1;
    } else if (strcmp(tag, "pos") == 0) {
        if (name->len != 2) goto done;
        Space256 w;
        if (!j_to_space(&w, name->items[1])) goto done;
        diag_H(d, out, &w, &one);
        ok = 1;
    } else if (strcmp(tag, "klpos") == 0) {
        if (name->len != 2) goto done;
        Flag256 f;
        if (!j_to_flag(&f, name->items[1])) goto done;
        ok = diag_R(d, out, &f, &one);
    } else if (strcmp(tag, "klupper") == 0) {
        if (name->len != 3 || name->items[1]->type != J_ARR || name->items[1]->len != 2) goto done;
        Space256 w; bv256_t v, rep;
        if (!j_to_space(&w, name->items[1]->items[0]) || !j_to_bv(&v, name->items[1]->items[1]) ||
            !j_to_bv(&rep, name->items[2])) goto done;
        if (bv_is_zero(reduce_vec(v, &w)) || !bv_is_zero(reduce_vec(bv_xor(rep, v), &w))) goto done;
        Space256 r_sp = make_space(&rep, 1);
        Flag256 f = {w, v};
        diag_H(d, out, &r_sp, &one);
        diag_h(d, out, &f, &mone);
        ok = diag_R(d, out, &f, &mone);
    } else if (strcmp(tag, "klflag") == 0) {
        if (name->len != 5) goto done;
        Flag256 f; Space256 z; bv256_t shift;
        if (!j_to_flag(&f, name->items[1]) || !j_to_space(&z, name->items[2]) ||
            name->items[3]->type != J_NUM || !j_to_bv(&shift, name->items[4])) goto done;
        int idx = atoi(name->items[3]->sval);
        for (int i = 0; i < f.w.n; ++i) if (!bv_is_zero(reduce_vec(f.w.r[i], &z))) goto done;
        if (bv_is_zero(reduce_vec(f.v, &z)) || !bv_is_zero(reduce_vec(shift, &z))) goto done;
        bv256_t u = bv_xor(f.v, shift);
        if (!bv_bit(u, idx)) goto done;
        bv256_t sz = supp_space(&z);
        bv256_t keep_rows[256]; int nk = 0;
        for (int j = 0; j < 256; ++j) if (bv_bit(sz, j) && j != idx) keep_rows[nk++] = bv_one_bit(j);
        Space256 ksp = make_space(keep_rows, nk);
        Space256 k = intersection_space(&z, &ksp);
        Flag256 fk = {k, u}, fz = {z, u};
        diag_h(d, out, &fk, &one);
        diag_h(d, out, &fz, &mone);
        ok = diag_R(d, out, &f, &mone);
    } else if (strcmp(tag, "cond") == 0 || strcmp(tag, "revcond") == 0) {
        if (name->len != 5) goto done;
        Space256 w, z; bv256_t v, shift;
        if (!j_to_space(&w, name->items[1]) || !j_to_bv(&v, name->items[2]) ||
            !j_to_space(&z, name->items[3]) || !j_to_bv(&shift, name->items[4])) goto done;
        for (int i = 0; i < z.n; ++i) if (!bv_is_zero(reduce_vec(z.r[i], &w))) goto done;
        if (!bv_is_zero(reduce_vec(shift, &w)) || bv_is_zero(reduce_vec(v, &w))) goto done;
        Flag256 f = {w, v}, g = {z, bv_xor(v, shift)};
        if (strcmp(tag, "cond") == 0) {
            ok = diag_R(d, out, &f, &one) && diag_R(d, out, &g, &mone);
        } else {
            ok = diag_R(d, out, &g, &one) && diag_R(d, out, &f, &mone);
            diag_h(d, out, &g, &one);
            diag_h(d, out, &f, &mone);
        }
    } else if (strcmp(tag, "bridge") == 0) {
        if (name->len != 3) goto done;
        Flag256 f, g;
        if (!j_to_flag(&f, name->items[1]) || !j_to_flag(&g, name->items[2])) goto done;
        Space256 com = join_spaces(&f.w, &g.w);
        com = join_vec(&com, bv_xor(g.v, f.v));
        if (bv_is_zero(reduce_vec(g.v, &com))) goto done;
        Flag256 same = {com, g.v};
        ok = diag_R(d, out, &g, &one) && diag_R(d, out, &f, &mone);
        diag_h(d, out, &g, &one);
        diag_h(d, out, &same, &mone);
    } else if (strcmp(tag, "conv") == 0 || strcmp(tag, "revconv") == 0) {
        if (name->len != 3) goto done;
        Flag256 f, g;
        if (!j_to_flag(&f, name->items[1]) || !j_to_flag(&g, name->items[2])) goto done;
        bv256_t sf = bv_or(supp_space(&f.w), f.v), sg = bv_or(supp_space(&g.w), g.v);
        if (!bv_is_zero(bv_and(sf, sg))) goto done;
        Flag256 z = {join_spaces(&f.w, &g.w), bv_xor(f.v, g.v)};
        if (strcmp(tag, "conv") == 0) {
            ok = diag_R(d, out, &f, &one) && diag_R(d, out, &z, &mone);
        } else {
            ok = diag_R(d, out, &z, &one) && diag_R(d, out, &f, &mone);
            diag_h(d, out, &z, &one);
            diag_h(d, out, &f, &mone);
        }
    } else if (strcmp(tag, "triangle") == 0 || strcmp(tag, "noise_gain") == 0 || strcmp(tag, "series_gain") == 0) {
        if (name->len != 4) goto done;
        Flag256 f0, g0, h0;
        if (!j_to_flag(&f0, name->items[1]) || !j_to_flag(&g0, name->items[2]) ||
            !j_to_flag(&h0, name->items[3])) goto done;
        int off = 0;
        Flag256 f = shift_flag(&f0, off); off += flag_width(&f0);
        Flag256 g = shift_flag(&g0, off); off += flag_width(&g0);
        Flag256 hf = shift_flag(&h0, off);
        if (strcmp(tag, "triangle") == 0) {
            ok = diag_distance(d, out, &f, &g, &one) &&
                 diag_distance(d, out, &g, &hf, &one) &&
                 diag_distance(d, out, &f, &hf, &mone);
        } else {
            int is_ng = (strcmp(tag, "noise_gain") == 0);
            Flag256 left, right, total;
            if (is_ng) {
                left.w = join_spaces(&f.w, &g.w); left.v = bv_xor(f.v, g.v);
                right.w = join_spaces(&g.w, &hf.w); right.v = bv_xor(g.v, hf.v);
                total.w = join_spaces(&left.w, &hf.w); total.v = bv_xor(left.v, hf.v);
            } else {
                left.w = join_spaces(&f.w, &g.w); left.w = join_vec(&left.w, bv_xor(f.v, g.v)); left.v = f.v;
                right.w = join_spaces(&g.w, &hf.w); right.w = join_vec(&right.w, bv_xor(g.v, hf.v)); right.v = g.v;
                total.w = join_spaces(&left.w, &hf.w); total.w = join_vec(&total.w, bv_xor(left.v, hf.v)); total.v = left.v;
            }
            const BigRat *sp = is_ng ? &one : &mone;
            const BigRat *sm = is_ng ? &mone : &one;
            diag_h(d, out, &left, sp); diag_h(d, out, &right, sp);
            diag_h(d, out, &g, sm); diag_h(d, out, &total, sm);
            ok = 1;
        }
    } else if (strcmp(tag, "channel_loss") == 0) {
        if (name->len != 6) goto done;
        Space256 w, k; bv256_t v, shift; Flag256 noise;
        if (!j_to_space(&w, name->items[1]) || !j_to_bv(&v, name->items[2]) ||
            !j_to_space(&k, name->items[3]) || !j_to_bv(&shift, name->items[4]) ||
            !j_to_flag(&noise, name->items[5])) goto done;
        for (int i = 0; i < k.n; ++i) if (!bv_is_zero(reduce_vec(k.r[i], &w))) goto done;
        if (!bv_is_zero(reduce_vec(shift, &w)) || bv_is_zero(reduce_vec(v, &w))) goto done;
        bv256_t sl = bv_or(bv_or(supp_space(&w), v), shift);
        bv256_t sn = bv_or(supp_space(&noise.w), noise.v);
        if (!bv_is_zero(bv_and(sl, sn))) goto done;
        Flag256 fine = {w, v}, coarse = {k, bv_xor(v, shift)};
        Flag256 nfine = {join_spaces(&fine.w, &noise.w), bv_xor(fine.v, noise.v)};
        Flag256 ncoarse = {join_spaces(&coarse.w, &noise.w), bv_xor(coarse.v, noise.v)};
        diag_h(d, out, &coarse, &one); diag_h(d, out, &fine, &mone);
        diag_h(d, out, &ncoarse, &mone); diag_h(d, out, &nfine, &one);
        ok = 1;
    } else if (strcmp(tag, "shearer") == 0) {
        if (name->len != 3 || name->items[2]->type != J_ARR) goto done;
        Space256 k;
        if (!j_to_space(&k, name->items[1])) goto done;
        int nf = name->items[2]->len;
        if (nf < 2 || nf > 64) goto done;
        bv256_t forms[64];
        for (int i = 0; i < nf; ++i) if (!j_to_bv(&forms[i], name->items[2]->items[i])) goto done;
        bv256_t all[320];
        for (int i = 0; i < k.n; ++i) all[i] = k.r[i];
        for (int i = 0; i < nf; ++i) all[k.n + i] = forms[i];
        Space256 top = make_space(all, k.n + nf);
        if (top.n != k.n + nf) goto done;
        for (int j = 0; j < nf; ++j) {
            int p = 0;
            for (int i = 0; i < k.n; ++i) all[p++] = k.r[i];
            for (int i = 0; i < nf; ++i) if (i != j) all[p++] = forms[i];
            Space256 face = make_space(all, p);
            diag_H(d, out, &face, &one);
        }
        BigRat mf; br_init(&mf); br_set_i64(&mf, 1 - nf, 1);
        diag_H(d, out, &top, &mf);
        diag_H(d, out, &k, &mone);
        br_free(&mf);
        ok = 1;
    } else if (strcmp(tag, "minor") == 0 || strcmp(tag, "column_gain") == 0) {
        Space256 w;
        if (name->len < 3 || !j_to_space(&w, name->items[1])) goto done;
        bv256_t full = supp_space(&w);
        if (strcmp(tag, "minor") == 0) {
            bv256_t cut;
            if (name->len != 3 || !j_to_bv(&cut, name->items[2])) goto done;
            if (!bv_is_zero(bv_and(cut, bv_not(full)))) goto done;
            Space256 r1 = restrict_space(&w, cut, 1);
            Space256 r2 = restrict_space(&w, bv_xor(full, cut), 0);
            diag_H(d, out, &w, &one); diag_H(d, out, &r1, &mone); diag_H(d, out, &r2, &mone);
            ok = 1;
        } else {
            if (name->len != 5 || name->items[2]->type != J_STR || name->items[4]->type != J_NUM) goto done;
            const char *dir = name->items[2]->sval;
            bv256_t mask;
            if (!j_to_bv(&mask, name->items[3])) goto done;
            int j = atoi(name->items[4]->sval);
            bv256_t bit = bv_one_bit(j);
            int shorten = (strcmp(dir, "contract") == 0);
            if (!shorten && strcmp(dir, "delete") != 0) goto done;
            if (bv_is_zero(bv_and(full, bit)) || !bv_is_zero(bv_and(mask, bv_not(full))) || !bv_is_zero(bv_and(mask, bit))) goto done;
            Space256 sm = restrict_space(&w, mask, shorten);
            Space256 ext = restrict_space(&w, bv_or(mask, bit), shorten);
            Space256 lg = restrict_space(&w, bv_xor(full, bit), shorten);
            if (ext.n != sm.n + shorten || w.n != lg.n + shorten) goto done;
            diag_H(d, out, &ext, &one); diag_H(d, out, &sm, &mone);
            diag_H(d, out, &lg, &one); diag_H(d, out, &w, &mone);
            ok = 1;
        }
    } else if (strcmp(tag, "fiberpos") == 0) {
        if (name->len != 3 || name->items[1]->type != J_ARR || name->items[1]->len != 2) goto done;
        Space256 fw, mat; bv256_t fv;
        if (!j_to_space(&fw, name->items[1]->items[0]) || !j_to_bv(&fv, name->items[1]->items[1]) ||
            !j_to_space(&mat, name->items[2])) goto done;
        Flag256 f = {fw, fv};
        int width = bv_bitlen(bv_or(supp_space(&fw), fv));
        int ncop = bv_bitlen(supp_space(&mat));
        bv256_t lab_r[256], top_r[512];
        int nl = 0;
        Flag256 cops[256];
        for (int j = 0; j < ncop; ++j) {
            cops[j] = shift_flag(&f, width * j);
            for (int i = 0; i < cops[j].w.n; ++i) {
                if (nl >= 256) goto done;
                lab_r[nl++] = cops[j].w.r[i];
            }
        }
        Space256 labels = make_space(lab_r, nl);
        int nt = 0;
        for (int i = 0; i < labels.n; ++i) top_r[nt++] = labels.r[i];
        for (int i = 0; i < mat.n; ++i) {
            bv256_t sumv = bv_zero();
            for (int j = 0; j < ncop; ++j) if (bv_bit(mat.r[i], j)) sumv = bv_xor(sumv, cops[j].v);
            top_r[nt++] = sumv;
        }
        Space256 top = make_space(top_r, nt);
        BigRat mm; br_init(&mm); br_set_i64(&mm, -mat.n, 1);
        diag_H(d, out, &top, &one); diag_H(d, out, &labels, &mone); diag_h(d, out, &f, &mm);
        br_free(&mm);
        ok = 1;
    } else {
        /* Disallowed or unknown tag in kl mode (e.g. klplus, general, tmix, etc.) */
        ok = 0;
    }

done:
    br_free(&one);
    br_free(&mone);
    return ok;
}

/* =========================================================================
 * 5. Exact Zero-Residual KL Identity & Full Certificate Verifier
 * ========================================================================= */

static int verify_kl_identity_exact(const JVal *entry, const BigRat *kl_cap,
                                    const BigRat *sc_a, const BigRat *sc_b, int n_curve,
                                    const BigRat *bound, int *max_bit_out, char *err, size_t errsz) {
    const JVal *jden = j_obj_get(entry, "weight_denominator");
    const JVal *jweights = j_obj_get(entry, "weights");
    if (!jden || jden->type != J_STR || !jweights || jweights->type != J_ARR || jweights->len < 1) {
        snprintf(err, errsz, "missing weight_denominator or weights");
        return 0;
    }
    BigInt denom; bi_init(&denom);
    if (!bi_from_dec(&denom, jden->sval, 0) || bi_is_zero(&denom)) {
        snprintf(err, errsz, "invalid weight_denominator");
        bi_free(&denom);
        return 0;
    }

    DiagKL diag;
    diag_init(&diag, 1);
    br_copy(&diag.kl_cap, kl_cap);

    /* Accumulate totals[id] = sum_i mult_i * row_i[id] (exact BigRat per coordinate) */
    int n_cap = 256;
    BigRat *acc = (BigRat *)malloc((size_t)n_cap * sizeof(BigRat));
    int *used = (int *)calloc((size_t)n_cap, sizeof(int));
    if (!acc || !used) exit(2);
    BigRat goal_acc; br_init(&goal_acc); br_set_i64(&goal_acc, 0, 1);

    BigInt mult; bi_init(&mult);
    BigRat mrat, term; br_init(&mrat); br_init(&term);
    int ok = 1;

    for (int wi = 0; wi < jweights->len; ++wi) {
        const JVal *pair = jweights->items[wi];
        if (!pair || pair->type != J_ARR || pair->len != 2 || pair->items[1]->type != J_STR) {
            snprintf(err, errsz, "malformed weight entry %d", wi);
            ok = 0; break;
        }
        if (!bi_from_dec(&mult, pair->items[1]->sval, 0) || bi_is_zero(&mult)) {
            snprintf(err, errsz, "nonpositive or non-decimal multiplier at %d", wi);
            ok = 0; break;
        }
        LinVec rv; lv_init(&rv);
        if (!diag_kl_row(&diag, &rv, pair->items[0], sc_a, sc_b, n_curve)) {
            snprintf(err, errsz, "invalid or disallowed kl row at weight %d", wi);
            lv_free(&rv); ok = 0; break;
        }
        bi_copy(&mrat.n, &mult); bi_set_i64(&mrat.d, 1);
        for (int ti = 0; ti < rv.len; ++ti) {
            int id = rv.ids[ti];
            br_mul(&term, &mrat, &rv.vals[ti]);
            if (id == -1) {
                br_add(&goal_acc, &goal_acc, &term);
            } else {
                if (id >= n_cap) {
                    int old = n_cap;
                    while (n_cap <= id) n_cap *= 2;
                    acc = (BigRat *)realloc(acc, (size_t)n_cap * sizeof(BigRat));
                    used = (int *)realloc(used, (size_t)n_cap * sizeof(int));
                    if (!acc || !used) exit(2);
                    memset(used + old, 0, (size_t)(n_cap - old) * sizeof(int));
                }
                if (!used[id]) { br_init(&acc[id]); br_set_i64(&acc[id], 0, 1); used[id] = 1; }
                br_add(&acc[id], &acc[id], &term);
            }
        }
        lv_free(&rv);
    }

    if (ok) {
        /* Expected: bound * primary() - goal, multiplied by denom */
        bv256_t p3 = bv_zero(); p3.w[0] = 3ULL;
        Space256 sp3 = make_space(&p3, 1);
        LinVec prim; lv_init(&prim);
        BigRat one; br_init(&one); br_set_i64(&one, 1, 1);
        diag_H(&diag, &prim, &sp3, &one);
        int prim_id = (prim.len == 1) ? prim.ids[0] : -999;
        lv_free(&prim); br_free(&one);

        BigRat exp_goal, exp_prim, drat;
        br_init(&exp_goal); br_init(&exp_prim); br_init(&drat);
        bi_copy(&drat.n, &denom); bi_set_i64(&drat.d, 1);
        bi_copy(&exp_goal.n, &denom); exp_goal.n.neg = 1; bi_set_i64(&exp_goal.d, 1);
        br_mul(&exp_prim, &drat, bound);

        if (br_cmp(&goal_acc, &exp_goal) != 0) {
            snprintf(err, errsz, "goal coordinate mismatch");
            ok = 0;
        }
        for (int id = 1; id < n_cap && ok; ++id) {
            if (!used[id] && id != prim_id) continue;
            if (id == prim_id) {
                if (!used[id] || br_cmp(&acc[id], &exp_prim) != 0) {
                    snprintf(err, errsz, "primary coordinate mismatch");
                    ok = 0;
                }
            } else if (!bi_is_zero(&acc[id].n)) {
                snprintf(err, errsz, "nonzero residual on symbol %d", id);
                ok = 0;
            }
        }
        br_free(&exp_goal); br_free(&exp_prim); br_free(&drat);
        if (max_bit_out && diag.max_bit_seen > *max_bit_out) *max_bit_out = diag.max_bit_seen;
    }

    for (int id = 0; id < n_cap; ++id) if (used[id]) br_free(&acc[id]);
    free(acc); free(used);
    br_free(&goal_acc); bi_free(&denom); bi_free(&mult); br_free(&mrat); br_free(&term);
    diag_free(&diag);
    return ok;
}

typedef struct {
    int n_klbranches;
    int n_klsteps;
    int total_kl_multipliers;
    int max_kl_bit_width;
    BigRat max_branch;
    BigRat exact_ckl;
    BigRat rep_ckl;
    BigRat rep_c18;
} VerifySummary;

static int verify_full_cert(const JVal *root, int quiet, VerifySummary *sum, char *err, size_t errsz) {
    memset(sum, 0, sizeof(*sum));
    br_init(&sum->max_branch); br_set_i64(&sum->max_branch, 0, 1);
    br_init(&sum->exact_ckl); br_set_i64(&sum->exact_ckl, 16, 1);
    br_init(&sum->rep_ckl); br_init(&sum->rep_c18);

    const JVal *jstart = j_obj_get(root, "elementary_start");
    const JVal *jtrial = j_obj_get(root, "kl_trial");
    const JVal *jcurve = j_obj_get(root, "kl_curve");
    const JVal *jids = j_obj_get(root, "identities");
    const JVal *jrep = j_obj_get(root, "reported");
    if (!jstart || jstart->type != J_STR || !jtrial || jtrial->type != J_STR ||
        !jcurve || jcurve->type != J_ARR || jcurve->len < 1 ||
        !jids || jids->type != J_ARR || !jrep || jrep->type != J_OBJ) {
        snprintf(err, errsz, "missing required top-level certificate fields");
        return 0;
    }

    BigRat start_cap, kl_trial, sixteen, one, zero;
    br_init(&start_cap); br_init(&kl_trial); br_init(&sixteen); br_init(&one); br_init(&zero);
    br_set_i64(&sixteen, 16, 1); br_set_i64(&one, 1, 1); br_set_i64(&zero, 0, 1);
    if (!br_parse(&start_cap, jstart->sval) || br_cmp(&start_cap, &sixteen) != 0) {
        snprintf(err, errsz, "elementary_start != 16");
        goto fail0;
    }
    if (!br_parse(&kl_trial, jtrial->sval) || br_cmp(&kl_trial, &zero) <= 0) {
        snprintf(err, errsz, "kl_trial <= 0");
        goto fail0;
    }

    int nc = jcurve->len;
    BigRat *ka = (BigRat *)malloc((size_t)nc * sizeof(BigRat));
    BigRat *kb = (BigRat *)malloc((size_t)nc * sizeof(BigRat));
    BigRat *sa = (BigRat *)malloc((size_t)nc * sizeof(BigRat));
    BigRat *sb = (BigRat *)malloc((size_t)nc * sizeof(BigRat));
    for (int i = 0; i < nc; ++i) { br_init(&ka[i]); br_init(&kb[i]); br_init(&sa[i]); br_init(&sb[i]); }
    for (int i = 0; i < nc; ++i) {
        const JVal *p = jcurve->items[i];
        if (!p || p->type != J_ARR || p->len != 2 || p->items[0]->type != J_STR || p->items[1]->type != J_STR ||
            !br_parse(&ka[i], p->items[0]->sval) || !br_parse(&kb[i], p->items[1]->sval) ||
            br_cmp(&ka[i], &zero) <= 0 || br_cmp(&kb[i], &zero) <= 0) {
            snprintf(err, errsz, "invalid kl_curve pair %d", i);
            goto fail_curve;
        }
    }

    int *seen_br = (int *)calloc((size_t)nc, sizeof(int));
    int seen_step = 0;
    BigRat prior_bound, cap, bnd, scale;
    br_init(&prior_bound); br_copy(&prior_bound, &sixteen);
    br_init(&cap); br_init(&bnd); br_init(&scale);

    for (int ii = 0; ii < jids->len; ++ii) {
        const JVal *ent = jids->items[ii];
        const JVal *jid = j_obj_get(ent, "id");
        const JVal *jmode = j_obj_get(ent, "mode");
        const JVal *jbnd = j_obj_get(ent, "bound");
        if (!jid || jid->type != J_STR || !jmode || jmode->type != J_STR || !jbnd || jbnd->type != J_STR ||
            !br_parse(&bnd, jbnd->sval) || br_cmp(&bnd, &zero) <= 0) {
            snprintf(err, errsz, "invalid identity entry %d", ii);
            goto fail_loop;
        }
        if (strncmp(jid->sval, "klbranch", 8) == 0) {
            if (seen_step) { snprintf(err, errsz, "DAG violation: %s after klstep", jid->sval); goto fail_loop; }
            if (strcmp(jmode->sval, "inner") != 0) { snprintf(err, errsz, "%s bad mode", jid->sval); goto fail_loop; }
            const JVal *jtgt = j_obj_get(ent, "target");
            if (!jtgt || jtgt->type != J_NUM) { snprintf(err, errsz, "%s missing target", jid->sval); goto fail_loop; }
            int idx = atoi(jtgt->sval);
            if (idx < 0 || idx >= nc || seen_br[idx]) { snprintf(err, errsz, "%s bad/dup target", jid->sval); goto fail_loop; }
            if (br_cmp(&bnd, &one) >= 0) { snprintf(err, errsz, "%s bound >= 1", jid->sval); goto fail_loop; }
            seen_br[idx] = 1;
            sum->n_klbranches++;
            if (br_cmp(&bnd, &sum->max_branch) > 0) br_copy(&sum->max_branch, &bnd);
        } else if (strncmp(jid->sval, "klstep", 6) == 0) {
            if (!seen_step) {
                for (int b = 0; b < nc; ++b) {
                    if (!seen_br[b]) { snprintf(err, errsz, "missing klbranch%d before %s", b, jid->sval); goto fail_loop; }
                }
                seen_step = 1;
            }
            if (strcmp(jmode->sval, "kl") != 0) { snprintf(err, errsz, "%s bad mode", jid->sval); goto fail_loop; }
            const JVal *juk = j_obj_get(ent, "use_klcurve");
            const JVal *jcap = j_obj_get(ent, "kl_cap");
            if (!juk || juk->type != J_BOOL || !juk->bval || !jcap || jcap->type != J_STR ||
                !br_parse(&cap, jcap->sval)) {
                snprintf(err, errsz, "%s missing use_klcurve/kl_cap", jid->sval); goto fail_loop;
            }
            if (br_cmp(&cap, &prior_bound) < 0) {
                snprintf(err, errsz, "%s circular kl_cap < prior_bound", jid->sval); goto fail_loop;
            }
            if (br_cmp(&bnd, &cap) >= 0) {
                snprintf(err, errsz, "%s non-descending bound >= kl_cap", jid->sval); goto fail_loop;
            }
            br_div(&scale, &cap, &kl_trial);
            if (br_cmp(&scale, &one) < 0) br_copy(&scale, &one);
            for (int i = 0; i < nc; ++i) {
                br_mul(&sa[i], &scale, &ka[i]);
                br_mul(&sb[i], &scale, &kb[i]);
            }
            if (!verify_kl_identity_exact(ent, &cap, sa, sb, nc, &bnd, &sum->max_kl_bit_width, err, errsz)) {
                goto fail_loop;
            }
            const JVal *jw = j_obj_get(ent, "weights");
            sum->total_kl_multipliers += jw->len;
            sum->n_klsteps++;
            br_copy(&prior_bound, &bnd);
            if (br_cmp(&bnd, &sum->exact_ckl) < 0) br_copy(&sum->exact_ckl, &bnd);
            if (!quiet && (sum->n_klsteps <= 5 || sum->n_klsteps % 50 == 0 || ii == jids->len - 1)) {
                printf("  [C99 OK] %-10s exact=", jid->sval);
                br_print_dec(&bnd, 12);
                printf(" (%d exact multipliers)\n", jw->len);
            }
        } else {
            snprintf(err, errsz, "unknown identity tag: %s", jid->sval);
            goto fail_loop;
        }
    }

    if (sum->n_klbranches != nc || sum->n_klsteps < 1 || sum->max_kl_bit_width >= 256) {
        snprintf(err, errsz, "incomplete identities or bit-width >= 256");
        goto fail_loop;
    }

    const JVal *jrkl = j_obj_get(jrep, "universal_kl");
    const JVal *jrcov = j_obj_get(jrep, "cover");
    if (!jrkl || jrkl->type != J_STR || !jrcov || jrcov->type != J_STR ||
        !br_parse(&sum->rep_ckl, jrkl->sval) || !br_parse(&sum->rep_c18, jrcov->sval)) {
        snprintf(err, errsz, "invalid reported bounds");
        goto fail_loop;
    }
    BigRat one_plus, tir_wr;
    br_init(&one_plus); br_init(&tir_wr);
    br_add(&one_plus, &one, &sum->rep_ckl);
    br_set_i64(&tir_wr, 498396287LL, 100000000LL);
    int head_ok = (br_cmp(&one_plus, &sum->rep_c18) == 0) &&
                  (br_cmp(&sum->exact_ckl, &sum->rep_ckl) < 0) &&
                  (br_cmp(&sum->rep_c18, &tir_wr) < 0);
    br_free(&one_plus); br_free(&tir_wr);
    if (!head_ok) {
        snprintf(err, errsz, "headline bound check failed (not strictly beating 498396287/100000000)");
        goto fail_loop;
    }

    free(seen_br);
    br_free(&prior_bound); br_free(&cap); br_free(&bnd); br_free(&scale);
    for (int i = 0; i < nc; ++i) { br_free(&ka[i]); br_free(&kb[i]); br_free(&sa[i]); br_free(&sb[i]); }
    free(ka); free(kb); free(sa); free(sb);
    br_free(&start_cap); br_free(&kl_trial); br_free(&sixteen); br_free(&one); br_free(&zero);
    return 1;

fail_loop:
    free(seen_br);
    br_free(&prior_bound); br_free(&cap); br_free(&bnd); br_free(&scale);
fail_curve:
    for (int i = 0; i < nc; ++i) { br_free(&ka[i]); br_free(&kb[i]); br_free(&sa[i]); br_free(&sb[i]); }
    free(ka); free(kb); free(sa); free(sb);
fail0:
    br_free(&start_cap); br_free(&kl_trial); br_free(&sixteen); br_free(&one); br_free(&zero);
    return 0;
}

/* =========================================================================
 * 6. 10 Planted-Error Adversarial Negative Controls
 * ========================================================================= */

static int run_negative_controls(const JVal *root) {
    const JVal *jids = j_obj_get(root, "identities");
    const JVal *jcurve = j_obj_get(root, "kl_curve");
    const JVal *jtrial = j_obj_get(root, "kl_trial");
    int nc = jcurve->len;
    BigRat kl_trial, one;
    br_init(&kl_trial); br_parse(&kl_trial, jtrial->sval);
    br_init(&one); br_set_i64(&one, 1, 1);
    BigRat *ka = (BigRat *)malloc((size_t)nc * sizeof(BigRat));
    BigRat *kb = (BigRat *)malloc((size_t)nc * sizeof(BigRat));
    BigRat *sa = (BigRat *)malloc((size_t)nc * sizeof(BigRat));
    BigRat *sb = (BigRat *)malloc((size_t)nc * sizeof(BigRat));
    for (int i = 0; i < nc; ++i) {
        br_init(&ka[i]); br_parse(&ka[i], jcurve->items[i]->items[0]->sval);
        br_init(&kb[i]); br_parse(&kb[i], jcurve->items[i]->items[1]->sval);
        br_init(&sa[i]); br_init(&sb[i]);
    }
    JVal *st0 = NULL;
    for (int i = 0; i < jids->len; ++i) {
        if (strcmp(j_obj_get(jids->items[i], "id")->sval, "klstep0") == 0) { st0 = jids->items[i]; break; }
    }
    BigRat cap0, bnd0, sc0;
    br_init(&cap0); br_parse(&cap0, j_obj_get(st0, "kl_cap")->sval);
    br_init(&bnd0); br_parse(&bnd0, j_obj_get(st0, "bound")->sval);
    br_init(&sc0); br_div(&sc0, &cap0, &kl_trial);
    if (br_cmp(&sc0, &one) < 0) br_copy(&sc0, &one);
    for (int i = 0; i < nc; ++i) { br_mul(&sa[i], &sc0, &ka[i]); br_mul(&sb[i], &sc0, &kb[i]); }

    char err[256];
    int pass = 0;
    JVal *jw = j_obj_get(st0, "weights");

    /* NC1: Perturb multiplier +1 */
    {
        char *orig = jw->items[0]->items[1]->sval;
        BigInt tmp, one_i; bi_init(&tmp); bi_init(&one_i); bi_set_i64(&one_i, 1);
        bi_from_dec(&tmp, orig, 0); bi_add(&tmp, &tmp, &one_i);
        char buf[64];
        snprintf(buf, sizeof(buf), "%s1", orig); /* strictly different decimal string */
        jw->items[0]->items[1]->sval = buf;
        int r = verify_kl_identity_exact(st0, &cap0, sa, sb, nc, &bnd0, NULL, err, sizeof(err));
        jw->items[0]->items[1]->sval = orig;
        bi_free(&tmp); bi_free(&one_i);
        if (!r) { printf("  [C99 PASS REJECT] nc01_perturb_multiplier -> %s\n", err); pass++; }
    }
    /* NC2: Zero multiplier */
    {
        char *orig = jw->items[0]->items[1]->sval;
        jw->items[0]->items[1]->sval = (char *)"0";
        int r = verify_kl_identity_exact(st0, &cap0, sa, sb, nc, &bnd0, NULL, err, sizeof(err));
        jw->items[0]->items[1]->sval = orig;
        if (!r) { printf("  [C99 PASS REJECT] nc02_zero_multiplier -> %s\n", err); pass++; }
    }
    /* NC3: Negative multiplier */
    {
        char *orig = jw->items[0]->items[1]->sval;
        jw->items[0]->items[1]->sval = (char *)"-7";
        int r = verify_kl_identity_exact(st0, &cap0, sa, sb, nc, &bnd0, NULL, err, sizeof(err));
        jw->items[0]->items[1]->sval = orig;
        if (!r) { printf("  [C99 PASS REJECT] nc03_negative_multiplier -> %s\n", err); pass++; }
    }
    /* NC4: Float weight string */
    {
        char *orig = jw->items[0]->items[1]->sval;
        jw->items[0]->items[1]->sval = (char *)"1.5";
        int r = verify_kl_identity_exact(st0, &cap0, sa, sb, nc, &bnd0, NULL, err, sizeof(err));
        jw->items[0]->items[1]->sval = orig;
        if (!r) { printf("  [C99 PASS REJECT] nc04_float_weight_string -> %s\n", err); pass++; }
    }
    /* NC5: Forbidden klplus row */
    {
        const char *bad_json = "[\"klplus\", [[], 1]]";
        JParser jp = {bad_json, 0, strlen(bad_json)};
        JVal *row = jp_val(&jp);
        DiagKL d; diag_init(&d, 1); br_copy(&d.kl_cap, &cap0); LinVec lv; lv_init(&lv);
        int r = diag_kl_row(&d, &lv, row, sa, sb, nc);
        lv_free(&lv); diag_free(&d); j_free(row);
        if (!r) { printf("  [C99 PASS REJECT] nc05_forbidden_klplus -> rejected\n"); pass++; }
    }
    /* NC6: Forbidden general row */
    {
        const char *bad_json = "[\"general\", [[], 1], [[], 2]]";
        JParser jp = {bad_json, 0, strlen(bad_json)};
        JVal *row = jp_val(&jp);
        DiagKL d; diag_init(&d, 1); br_copy(&d.kl_cap, &cap0); LinVec lv; lv_init(&lv);
        int r = diag_kl_row(&d, &lv, row, sa, sb, nc);
        lv_free(&lv); diag_free(&d); j_free(row);
        if (!r) { printf("  [C99 PASS REJECT] nc06_forbidden_general -> rejected\n"); pass++; }
    }
    /* NC7: Trivial self-match tautology */
    {
        const char *bad_json = "[\"klself_match\", [[], 1], [[], 1]]";
        JParser jp = {bad_json, 0, strlen(bad_json)};
        JVal *row = jp_val(&jp);
        DiagKL d; diag_init(&d, 1); br_copy(&d.kl_cap, &cap0); LinVec lv; lv_init(&lv);
        int r = diag_kl_row(&d, &lv, row, sa, sb, nc);
        lv_free(&lv); diag_free(&d); j_free(row);
        if (!r) { printf("  [C99 PASS REJECT] nc07_trivial_self_match -> rejected\n"); pass++; }
    }
    /* NC8: Decoded raw-raw klself_mix tautology */
    {
        const char *bad_json = "[\"klself_mix\", [[1, 2], 4], [[], 8], \"1/2\"]";
        JParser jp = {bad_json, 0, strlen(bad_json)};
        JVal *row = jp_val(&jp);
        DiagKL d; diag_init(&d, 1); br_copy(&d.kl_cap, &cap0); LinVec lv; lv_init(&lv);
        int r = diag_kl_row(&d, &lv, row, sa, sb, nc);
        lv_free(&lv); diag_free(&d); j_free(row);
        if (!r) { printf("  [C99 PASS REJECT] nc08_raw_raw_mix_tautology -> rejected\n"); pass++; }
    }
    /* NC9: Unscaled kl_curve when kl_cap=16 > kl_trial */
    {
        int r = verify_kl_identity_exact(st0, &cap0, ka, kb, nc, &bnd0, NULL, err, sizeof(err));
        if (!r) { printf("  [C99 PASS REJECT] nc09_unscaled_curve -> %s\n", err); pass++; }
    }
    /* NC10: Forged bound (exact bound shifted down by 1/1000000) */
    {
        BigRat eps, bad_bnd; br_init(&eps); br_init(&bad_bnd);
        br_set_i64(&eps, 1, 1000000); br_sub(&bad_bnd, &bnd0, &eps);
        int r = verify_kl_identity_exact(st0, &cap0, sa, sb, nc, &bad_bnd, NULL, err, sizeof(err));
        br_free(&eps); br_free(&bad_bnd);
        if (!r) { printf("  [C99 PASS REJECT] nc10_forged_bound -> %s\n", err); pass++; }
    }

    for (int i = 0; i < nc; ++i) { br_free(&ka[i]); br_free(&kb[i]); br_free(&sa[i]); br_free(&sb[i]); }
    free(ka); free(kb); free(sa); free(sb);
    br_free(&kl_trial); br_free(&one); br_free(&cap0); br_free(&bnd0); br_free(&sc0);
    printf("C99 NEGATIVE CONTROLS: %d/10 REJECTED CLEANLY!\n", pass);
    return pass == 10;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <c18a_cert.json> [--self-test] [--quiet]\n", argv[0]);
        return 2;
    }
    const char *path = argv[1];
    int self_test = 0, quiet = 0;
    for (int i = 2; i < argc; ++i) {
        if (strcmp(argv[i], "--self-test") == 0) self_test = 1;
        if (strcmp(argv[i], "--quiet") == 0) quiet = 1;
    }
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror("fopen"); return 2; }
    fseek(fp, 0, SEEK_END);
    long fsz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)fsz + 1);
    if (!buf) { fclose(fp); return 2; }
    if (fread(buf, 1, (size_t)fsz, fp) != (size_t)fsz) { free(buf); fclose(fp); return 2; }
    buf[fsz] = '\0';
    fclose(fp);

    JParser jp = {buf, 0, (size_t)fsz};
    JVal *root = jp_val(&jp);
    free(buf);
    if (!root) { fprintf(stderr, "JSON parse error\n"); return 1; }

    VerifySummary sum;
    char err[256] = {0};
    int ok = verify_full_cert(root, quiet, &sum, err, sizeof(err));
    if (!ok) {
        fprintf(stderr, "C99 VERIFICATION FAILED: %s\n", err);
        br_free(&sum.max_branch); br_free(&sum.exact_ckl); br_free(&sum.rep_ckl); br_free(&sum.rep_c18);
        j_free(root);
        return 1;
    }
    printf("\n=== ZERO-DEP ISO C99 EXACT ARBITRARY-PRECISION VERIFICATION PASSED ===\n");
    printf("  klbranches checked:    %d (max ratio = ", sum.n_klbranches);
    br_print_dec(&sum.max_branch, 12); printf(" < 1)\n");
    printf("  klsteps replayed:      %d (%d exact positive multipliers, ZERO coordinate residual)\n",
           sum.n_klsteps, sum.total_kl_multipliers);
    printf("  max KL bit-width:      %d (< 256)\n", sum.max_kl_bit_width);
    printf("  Exact universal c_KL:  "); br_print_dec(&sum.exact_ckl, 12); printf("\n");
    printf("  Reported cover C_18:   "); br_print_dec(&sum.rep_c18, 12);
    printf(" (< 4.983962870 [Tir2026-18a-v2]!)\n");

    int nc_ok = 1;
    if (self_test) {
        printf("\n=== RUNNING 10 C99 ADVERSARIAL NEGATIVE CONTROLS ===\n");
        nc_ok = run_negative_controls(root);
    }
    br_free(&sum.max_branch); br_free(&sum.exact_ckl); br_free(&sum.rep_ckl); br_free(&sum.rep_c18);
    j_free(root);
    return nc_ok ? 0 : 1;
}
