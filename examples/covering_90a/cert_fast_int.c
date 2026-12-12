#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

// 100% ZERO-FLOAT 128-BIT OUTWARD-ROUNDED VERIFIER FOR C_90 (FAST POWER-OF-2 SCALE W = 2^60)!
// ZERO floating-point in any bound computation!
// ZERO Gt grid interpolation! ZERO smC extrapolation!
// Exact Theorems 1, 2, 3 + exact (sig, tau) and (tau, sig, divs) grouping!
// CLI: ./cert_fast_int <deltas_file> <K> <smooth_lim> <R_lim> [P_mid_max] [P_R_max] [fix_tail] [HD_MAX] [HSIG_D] [tau0_max]

typedef unsigned __int128 u128;

#define W_BITS 60
#define W_ONE  ((u128)1 << W_BITS)
#define W_MASK (W_ONE - 1)
#define U_BITS 50
#define U_ONE  ((u128)1 << U_BITS)
#define WU_SH  (W_BITS - U_BITS)
#define M2_BITS 40
#define M2_ONE ((u128)1 << M2_BITS)
#define WM2_SH (W_BITS - M2_BITS)
#define M3_BITS 20
#define M3_ONE ((u128)1 << M3_BITS)
#define WM3_SH (W_BITS - M3_BITS)
#define D_DEN  ((u128)1000000ULL)
#define MAX_PRIME 10000000

static inline u128 div_dn(u128 a, u128 b) { return a / b; }
static inline u128 div_up(u128 a, u128 b) { return (a + b - 1) / b; }

static inline u128 mul_dn_W(u128 a, u128 b) {
    if ((a >> 64) == 0 && (b >> 64) == 0) return (a * b) >> W_BITS;
    u128 aq = a >> W_BITS, ar = a & W_MASK, bq = b >> W_BITS, br = b & W_MASK;
    return ((aq * bq) << W_BITS) + aq * br + ar * bq + ((ar * br) >> W_BITS);
}
static inline u128 mul_up_W(u128 a, u128 b) {
    if ((a >> 64) == 0 && (b >> 64) == 0) return (a * b + W_MASK) >> W_BITS;
    u128 aq = a >> W_BITS, ar = a & W_MASK, bq = b >> W_BITS, br = b & W_MASK;
    return ((aq * bq) << W_BITS) + aq * br + ar * bq + ((ar * br + W_MASK) >> W_BITS);
}

static int *primes;
static int nprimes = 0;

static void sieve(int limit) {
    uint8_t *c = (uint8_t *)calloc(limit + 1, 1);
    primes = (int *)malloc(700000 * sizeof(int));
    for (int i = 2; i <= limit; i++) if (!c[i]) {
        primes[nprimes++] = i;
        if ((long long)i * i <= limit) for (int j = i * i; j <= limit; j += i) c[j] = 1;
    }
    free(c);
}

static u128 *Q_lo = NULL, *Q_hi = NULL;
static u128 I0_hi_W = 0;

static int compute_shearer_exact(int np0, int K) {
    int nsub = 1 << np0;
    u128 *w_hi = (u128 *)calloc(nsub, sizeof(u128));
    for (int mask = 1; mask < nsub; mask++) {
        u128 prod_qm1 = 1;
        for (int i = 0; i < np0; i++) if (mask & (1 << i)) prod_qm1 *= (u128)(primes[i] - 1);
        w_hi[mask] = div_up(W_ONE, prod_qm1);
    }
    int sd[64], si[64], sm[64], sp = 0;
    sd[sp] = 1; si[sp] = 0; sm[sp] = 0; sp++;
    while (sp > 0) {
        sp--;
        int d = sd[sp], idx = si[sp], mask = sm[sp];
        if (idx == np0) {
            if (mask > 0 && d < K) {
                u128 sub = div_dn(W_ONE, (u128)d);
                w_hi[mask] = (w_hi[mask] > sub) ? (w_hi[mask] - sub) : 0;
            }
            continue;
        }
        long long p = primes[idx];
        sd[sp] = d; si[sp] = idx + 1; sm[sp] = mask; sp++;
        long long v = (long long)d * p;
        while (v < K) { sd[sp] = (int)v; si[sp] = idx + 1; sm[sp] = mask | (1 << idx); sp++; v *= p; }
    }
    if (Q_lo) free(Q_lo); if (Q_hi) free(Q_hi);
    Q_lo = (u128 *)calloc(nsub, sizeof(u128));
    Q_hi = (u128 *)calloc(nsub, sizeof(u128));
    Q_lo[0] = Q_hi[0] = W_ONE;
    int ok = 1;
    for (int U = 1; U < nsub; U++) {
        int b = U & (-U), rest = U ^ b;
        u128 sub_hi = 0, sub_lo = 0;
        for (int T = rest; ; T = (T - 1) & rest) {
            int S = T | b;
            sub_hi += mul_up_W(w_hi[S], Q_hi[U ^ S]);
            sub_lo += mul_dn_W(w_hi[S], Q_lo[U ^ S]);
            if (T == 0) break;
        }
        if (Q_lo[rest] <= sub_hi) { ok = 0; Q_lo[U] = 0; }
        else Q_lo[U] = Q_lo[rest] - sub_hi;
        Q_hi[U] = (Q_hi[rest] > sub_lo) ? (Q_hi[rest] - sub_lo) : 0;
    }
    I0_hi_W = W_ONE - Q_lo[nsub - 1];
    free(w_hi);
    return ok;
}

#define H0 250000
static int sm7[2048], nsm7 = 0, sm7_idx[H0 + 1], sm7_mul[2048][11];
static int sm7_le[8193], nsmW = 0, nsm512 = 0, sm7_512_mul[128][11];
static int sm7_omega[2048], sm7_le64[65], g_nsm64 = 0;
#define W_CUT 512
#define MAX_C 128
static int nsmC = 0, smC_mul[MAX_C][11];

static int cmp_int(const void *a, const void *b) { return (*(const int *)a) - (*(const int *)b); }
static int cmp_int_desc(const void *a, const void *b) { return (*(const int *)b) - (*(const int *)a); }

static void init_sm7(void) {
    nsm7 = 0;
    for (long long a = 1; a <= H0; a *= 2)
      for (long long b = a; b <= H0; b *= 3)
        for (long long c = b; c <= H0; c *= 5)
          for (long long d = c; d <= H0; d *= 7)
            sm7[nsm7++] = (int)d;
    qsort(sm7, nsm7, sizeof(int), cmp_int);
    for (int i = 0; i <= H0; i++) sm7_idx[i] = -1;
    for (int i = 0; i < nsm7; i++) {
        sm7_idx[sm7[i]] = i;
        int x = sm7[i], om = 0;
        for (int p = 2; p <= 7; p++) while (x % p == 0) { om++; x /= p; }
        sm7_omega[i] = om;
    }
    for (int i = 0; i < nsm7; i++)
        for (int d = 1; d <= 10; d++) {
            long long prod = (long long)sm7[i] * d;
            sm7_mul[i][d] = (prod <= H0) ? sm7_idx[prod] : -1;
        }
    nsmW = 0; while (nsmW < nsm7 && sm7[nsmW] <= 8192) nsmW++;
    nsm512 = 0; while (nsm512 < nsm7 && sm7[nsm512] <= 512) nsm512++;
    nsmC = 0; while (nsmC < nsm7 && sm7[nsmC] <= W_CUT) nsmC++;
    g_nsm64 = 0; while (g_nsm64 < nsm7 && sm7[g_nsm64] <= 64) g_nsm64++;
    int cur = 0; for (int w = 0; w <= 8192; w++) { while (cur < nsmW && sm7[cur] <= w) cur++; sm7_le[w] = cur; }
    cur = 0; for (int w = 0; w <= 64; w++) { while (cur < g_nsm64 && sm7[cur] <= w) cur++; sm7_le64[w] = cur; }
    for (int i = 0; i < nsm512; i++)
        for (int d = 1; d <= 10; d++) { int nj = sm7_mul[i][d]; sm7_512_mul[i][d] = (nj < 0 || nj >= nsm512) ? (nsm512 - 1) : nj; }
    for (int i = 0; i < nsmC; i++)
        for (int d = 1; d <= 10; d++) { int nj = sm7_mul[i][d]; smC_mul[i][d] = (nj >= 0 && nj < nsmC) ? nj : -1; }
}

static int D_sig[192][28];
static void init_D_sig(void) {
    for (int s = 0; s < 192; s++) {
        int t = s;
        int e13 = t % 2; t /= 2; int e11 = t % 2; t /= 2; int e7 = t % 2; t /= 2;
        int e5 = t % 2; t /= 2; int e3 = t % 3; t /= 3; int e2 = t;
        int num = 1;
        for (int i = 0; i < e2; i++) num *= 2;
        for (int i = 0; i < e3; i++) num *= 3;
        if (e5) num *= 5; if (e7) num *= 7; if (e11) num *= 11; if (e13) num *= 13;
        for (int a = 0; a < 28; a++) { int cnt = 0; for (int d = 1; d < a; d++) if (num % d == 0) cnt++; D_sig[s][a] = cnt; }
    }
}

static u128 pmf0_hi[H0 + 1], pmf0_lo[H0 + 1], cdf0_hi[H0 + 1], et0_lo[H0 + 1];
static u128 M0_lo, M0_hi, M1_lo, M1_hi, M2_hi, M3_hi;

typedef struct { int t; u128 hi, lo; } SpEnt;
typedef struct { SpEnt *e; int n; } SpPMF;

static void build_half_exact(int start_idx, int len, SpPMF *out) {
    int nmask = 1 << len;
    u128 *b_hi = (u128 *)calloc(H0 + 1, sizeof(u128)), *b_lo = (u128 *)calloc(H0 + 1, sizeof(u128));
    u128 *n_hi = (u128 *)calloc(H0 + 1, sizeof(u128)), *n_lo = (u128 *)calloc(H0 + 1, sizeof(u128));
    int *act = (int *)malloc((H0 + 1) * sizeof(int)), *act2 = (int *)malloc((H0 + 1) * sizeof(int));
    u128 p0_hi[16], p0_lo[16], pd_hi[16][70], pd_lo[16][70];
    int dmax[16];
    for (int k = 0; k < len; k++) {
        u128 p = (u128)primes[start_idx + k];
        p0_hi[k] = div_up(W_ONE * (p - 1), p);
        p0_lo[k] = div_dn(W_ONE * (p - 1), p);
        u128 pw = p; int dm = 1;
        while (pw <= W_ONE && dm < 62) { pw *= p; dm++; }
        dmax[k] = dm;
        // Exact tail P(D_p > dm) = 1/p^dm; here pw = p^dm!
        pd_hi[k][1] = div_up(W_ONE, pw);
        pd_lo[k][1] = 0;
        u128 denom = p;
        for (int d = 2; d <= dm; d++) {
            denom *= p;
            pd_hi[k][d] = div_up(W_ONE * (p - 1), denom);
            pd_lo[k][d] = div_dn(W_ONE * (p - 1), denom);
        }
    }
    for (int mask = 0; mask < nmask; mask++) {
        u128 bhi = W_ONE, blo = W_ONE;
        for (int k = 0; k < len; k++) if (!(mask & (1 << k))) {
            bhi = mul_up_W(bhi, p0_hi[k]);
            blo = mul_dn_W(blo, p0_lo[k]);
        }
        int nact = 1; act[0] = 1; b_hi[1] = bhi; b_lo[1] = blo;
        for (int k = 0; k < len; k++) {
            if (!(mask & (1 << k))) continue;
            int dm = dmax[k], nact2 = 0;
            for (int ai = 0; ai < nact; ai++) {
                int t = act[ai]; u128 vh = b_hi[t], vl = b_lo[t]; b_hi[t] = b_lo[t] = 0;
                if (vh == 0) continue;
                for (int d = 1; d <= dm; d++) {
                    long long nt = (long long)t * d; if (nt > H0) break;
                    u128 ah = mul_up_W(vh, pd_hi[k][d]);
                    u128 al = mul_dn_W(vl, pd_lo[k][d]);
                    if (ah == 0 && al == 0) continue;
                    if (n_hi[nt] == 0 && n_lo[nt] == 0) act2[nact2++] = (int)nt;
                    n_hi[nt] += ah; n_lo[nt] += al;
                }
            }
            for (int ai = 0; ai < nact2; ai++) { int t = act2[ai]; b_hi[t] = n_hi[t]; b_lo[t] = n_lo[t]; n_hi[t] = n_lo[t] = 0; act[ai] = t; }
            nact = nact2;
        }
        out[mask].n = nact;
        out[mask].e = (SpEnt *)malloc(nact * sizeof(SpEnt));
        for (int ai = 0; ai < nact; ai++) { int t = act[ai]; out[mask].e[ai].t = t; out[mask].e[ai].hi = b_hi[t]; out[mask].e[ai].lo = b_lo[t]; b_hi[t] = b_lo[t] = 0; }
    }
    free(b_hi); free(b_lo); free(n_hi); free(n_lo); free(act); free(act2);
}

static void build_tau0_exact(int np0) {
    int nsub = 1 << np0, full = nsub - 1;
    u128 *p0h = (u128*)malloc(nsub*sizeof(u128)), *p0l = (u128*)malloc(nsub*sizeof(u128));
    u128 *p1h = (u128*)malloc(nsub*sizeof(u128)), *p1l = (u128*)malloc(nsub*sizeof(u128));
    u128 *p2h = (u128*)malloc(nsub*sizeof(u128)), *p3h = (u128*)malloc(nsub*sizeof(u128));
    p0h[0] = p0l[0] = p1h[0] = p1l[0] = W_ONE;
    p2h[0] = M2_ONE; p3h[0] = M3_ONE;
    for (int i = 0; i < np0; i++) {
        int bit = 1 << i;
        u128 p = (u128)primes[i], pm1 = p - 1;
        u128 mh = div_up(W_ONE * pm1, p), ml = div_dn(W_ONE * pm1, p);
        u128 h0h = div_up(W_ONE, p), h0l = div_dn(W_ONE, p);
        u128 h1h = div_up(W_ONE * (2*p - 1), p * pm1), h1l = div_dn(W_ONE * (2*p - 1), p * pm1);
        u128 h2h = div_up(W_ONE * (4*p*p - 3*p + 1), p * pm1 * pm1);
        u128 h3h = div_up(W_ONE * (8*p*p*p - 5*p*p + 4*p - 1), p * pm1 * pm1 * pm1);
        for (int m = 0; m < bit; m++) {
            p0h[m|bit] = mul_up_W(p0h[m], h0h); p0h[m] = mul_up_W(p0h[m], mh);
            p0l[m|bit] = mul_dn_W(p0l[m], h0l); p0l[m] = mul_dn_W(p0l[m], ml);
            p1h[m|bit] = mul_up_W(p1h[m], h1h); p1h[m] = mul_up_W(p1h[m], mh);
            p1l[m|bit] = mul_dn_W(p1l[m], h1l); p1l[m] = mul_dn_W(p1l[m], ml);
            p2h[m|bit] = mul_up_W(p2h[m], h2h); p2h[m] = mul_up_W(p2h[m], mh);
            p3h[m|bit] = mul_up_W(p3h[m], h3h); p3h[m] = mul_up_W(p3h[m], mh);
        }
    }
    M0_lo = M0_hi = M1_lo = M1_hi = M2_hi = M3_hi = 0;
    for (int m = 0; m < nsub; m++) {
        u128 qh = Q_hi[full ^ m], ql = Q_lo[full ^ m];
        M0_hi += mul_up_W(qh, p0h[m]); M0_lo += mul_dn_W(ql, p0l[m]);
        M1_hi += mul_up_W(qh, p1h[m]); M1_lo += mul_dn_W(ql, p1l[m]);
        M2_hi += mul_up_W(qh, p2h[m]); M3_hi += mul_up_W(qh, p3h[m]);
    }
    free(p0h); free(p0l); free(p1h); free(p1l); free(p2h); free(p3h);

    memset(pmf0_hi, 0, sizeof(pmf0_hi)); memset(pmf0_lo, 0, sizeof(pmf0_lo));
    int lenA = np0 / 2, lenB = np0 - lenA;
    int nA = 1 << lenA, nB = 1 << lenB;
    SpPMF *pA = (SpPMF*)calloc(nA, sizeof(SpPMF)), *pB = (SpPMF*)calloc(nB, sizeof(SpPMF));
    build_half_exact(0, lenA, pA); build_half_exact(lenA, lenB, pB);
    u128 *G_hi = (u128*)calloc(H0 + 1, sizeof(u128)), *G_lo = (u128*)calloc(H0 + 1, sizeof(u128));
    int *nz_t = (int*)malloc((H0 + 1) * sizeof(int));
    for (int mA = 0; mA < nA; mA++) {
        int nnz = 0;
        for (int mB = 0; mB < nB; mB++) {
            u128 qh = Q_hi[full ^ (mA | (mB << lenA))], ql = Q_lo[full ^ (mA | (mB << lenA))];
            const SpEnt *eb = pB[mB].e; int nb = pB[mB].n;
            for (int j = 0; j < nb; j++) {
                int t = eb[j].t;
                if (G_hi[t] == 0 && G_lo[t] == 0) nz_t[nnz++] = t;
                G_hi[t] += mul_up_W(qh, eb[j].hi);
                G_lo[t] += mul_dn_W(ql, eb[j].lo);
            }
        }
        qsort(nz_t, nnz, sizeof(int), cmp_int);
        const SpEnt *ea = pA[mA].e; int na = pA[mA].n;
        for (int i = 0; i < na; i++) {
            int t1 = ea[i].t; u128 ah = ea[i].hi, al = ea[i].lo; int lim = H0 / t1;
            for (int j = 0; j < nnz; j++) {
                int t2 = nz_t[j]; if (t2 > lim) break;
                pmf0_hi[t1 * t2] += mul_up_W(ah, G_hi[t2]);
                pmf0_lo[t1 * t2] += mul_dn_W(al, G_lo[t2]);
            }
        }
        for (int j = 0; j < nnz; j++) { G_hi[nz_t[j]] = G_lo[nz_t[j]] = 0; }
    }
    free(G_hi); free(G_lo); free(nz_t);
    for (int m = 0; m < nA; m++) free(pA[m].e);
    for (int m = 0; m < nB; m++) free(pB[m].e);
    free(pA); free(pB);

    cdf0_hi[0] = et0_lo[0] = 0;
    for (int t = 1; t <= H0; t++) {
        cdf0_hi[t] = cdf0_hi[t - 1] + pmf0_hi[t];
        et0_lo[t]  = et0_lo[t - 1]  + pmf0_lo[t] * (u128)t;
    }
}

typedef struct { uint64_t n; int tau; u128 prob_lo; uint8_t exps[16]; uint8_t sig; } SmoothN;
static SmoothN *slist = NULL;
static int nslist = 0, slist_cap = 0;
static int *n_divs = NULL, *n_div_off = NULL;
static u128 P0_norm_lo_W = 0;
static int g_full = 0;

static void gen_smooth(int idx, int np0, uint64_t cur, int tau, uint16_t supp, uint8_t *exps, uint64_t limit) {
    if (idx == np0) {
        if (nslist >= slist_cap) { slist_cap = slist_cap ? slist_cap * 2 : 65536; slist = (SmoothN*)realloc(slist, slist_cap * sizeof(SmoothN)); }
        slist[nslist].n = cur; slist[nslist].tau = tau;
        u128 qW = Q_lo[g_full ^ supp];
        slist[nslist].prob_lo = (mul_dn_W(qW, P0_norm_lo_W)) / (u128)cur;
        memcpy(slist[nslist].exps, exps, 16);
        int e2 = exps[0] > 3 ? 3 : exps[0], e3 = exps[1] > 2 ? 2 : exps[1];
        int e5 = exps[2] >= 1 ? 1 : 0, e7 = exps[3] >= 1 ? 1 : 0;
        int e11 = exps[4] >= 1 ? 1 : 0, e13 = exps[5] >= 1 ? 1 : 0;
        slist[nslist].sig = (uint8_t)(((((e2*3 + e3)*2 + e5)*2 + e7)*2 + e11)*2 + e13);
        nslist++;
        return;
    }
    uint64_t p = (uint64_t)primes[idx], val = cur; int e = 0;
    while (val <= limit) {
        exps[idx] = (uint8_t)e;
        uint16_t ns = e ? (supp | (1u << idx)) : supp;
        gen_smooth(idx + 1, np0, val, tau * (e + 1), ns, exps, limit);
        if (val > limit / p) break;
        val *= p; e++;
    }
}

static int *g_by_sig = NULL, g_sig_off[193];

static void build_smooth_exact(int np0, uint64_t limit, int max_h) {
    g_full = (1 << np0) - 1;
    P0_norm_lo_W = W_ONE;
    for (int i = 0; i < np0; i++) P0_norm_lo_W = (P0_norm_lo_W * (u128)(primes[i] - 1)) / (u128)primes[i];
    nslist = 0; uint8_t exps[16] = {0};
    gen_smooth(0, np0, 1, 1, 0, exps, limit);
    if (n_divs) free(n_divs); if (n_div_off) free(n_div_off);
    n_div_off = (int*)malloc((nslist + 1) * sizeof(int));
    size_t cap = (size_t)nslist * 16; n_divs = (int*)malloc(cap * sizeof(int));
    size_t tot = 0;
    for (int i = 0; i < nslist; i++) {
        n_div_off[i] = (int)tot;
        int divs[2048], nd = 1; divs[0] = 1;
        for (int j = 0; j < np0; j++) {
            int e = slist[i].exps[j]; if (!e) continue;
            int q = primes[j], old = nd;
            for (int r = 0; r < old; r++) {
                long long v = divs[r];
                for (int k = 1; k <= e; k++) { v *= q; if (v >= max_h) break; divs[nd++] = (int)v; }
            }
        }
        qsort(divs, nd, sizeof(int), cmp_int);
        if (tot + nd > cap) { cap = (tot + nd) * 2; n_divs = (int*)realloc(n_divs, cap * sizeof(int)); }
        memcpy(n_divs + tot, divs, nd * sizeof(int));
        tot += nd;
    }
    n_div_off[nslist] = (int)tot;
    int sig_cnt[192] = {0};
    for (int i = 0; i < nslist; i++) sig_cnt[slist[i].sig]++;
    g_sig_off[0] = 0; for (int s = 0; s < 192; s++) g_sig_off[s + 1] = g_sig_off[s] + sig_cnt[s];
    if (g_by_sig) free(g_by_sig);
    g_by_sig = (int*)malloc(nslist * sizeof(int));
    int cur_pos[192]; memcpy(cur_pos, g_sig_off, 192 * sizeof(int));
    for (int i = 0; i < nslist; i++) g_by_sig[cur_pos[slist[i].sig]++] = i;
}

static uint32_t d_num[15000];
static uint32_t dhi_num = 440000;

static inline u128 d_lo_W(uint32_t dn) { return div_dn((u128)dn * W_ONE, D_DEN); }
static inline u128 d_hi_W(uint32_t dn) { return div_up((u128)dn * W_ONE, D_DEN); }
static inline u128 c_hi_W(uint32_t dn) { return div_up(W_ONE * D_DEN, D_DEN - dn); }
static inline u128 c_lo_W(uint32_t dn) { return div_dn(W_ONE * D_DEN, D_DEN - dn); }

#define HR_MAX 55000
#define HSIG_U 3200
static u128 g_u_hi_p[HR_MAX + 1], g_u_hi_m[HR_MAX + 1];
static u128 g_u_mid_p[192][HSIG_U + 1], g_u_mid_m[192][HSIG_U + 1];
static u128 g_alpha_cut16_lo = 0;

static inline u128 calc_B_fast(u128 alpha_lo, const u128 *u_p, const u128 *u_m, int u_maxh, u128 inv_pm1_lo, u128 inv_p_hi, const u128 *pk_base, int h) {
    u128 pos = mul_dn_W(alpha_lo, (u128)h * inv_pm1_lo);
    for (int k = 2; k <= 10; k++) {
        long long kh = (long long)k * h;
        if (kh > u_maxh) break;
        if (u_m[kh] > 0) pos += mul_dn_W(u_m[kh] << WU_SH, pk_base[k]);
    }
    u128 neg = (h <= u_maxh && u_p[h] > 0) ? mul_up_W(u_p[h] << WU_SH, inv_p_hi) : 0;
    return (pos > neg) ? (pos - neg) : 0;
}

static inline u128 calc_loc_gain(u128 dlo, u128 c_lo, u128 a_hi, u128 B_lo) {
    if (a_hi >= dlo) return 0;
    u128 kap_hi = div_up(W_ONE * W_ONE, W_ONE - a_hi);
    if (c_lo <= kap_hi) return 0;
    u128 del_lo = c_lo - kap_hi;
    u128 cap = W_ONE - a_hi;
    u128 eff = (B_lo < cap) ? B_lo : cap;
    return mul_dn_W(del_lo, eff);
}

static inline u128 prop_thm3_1d_fast(const u128 *d_arr, int max_h, u128 dhi, u128 c_lo, u128 p0_cp, u128 inv_p_hi, const u128 *pk_base, u128 a_lo, int h) {
    u128 sum_hi = 0;
    for (int k = 2; k <= 6; k++) {
        long long kh = (long long)k * h;
        if (kh > max_h) break;
        if (d_arr[kh] > 0) sum_hi += mul_dn_W(d_arr[kh], pk_base[k]);
    }
    u128 v_cp = mul_dn_W(p0_cp, d_arr[h]) + mul_dn_W(c_lo, sum_hi);
    if (a_lo >= dhi) return v_cp;
    u128 kap_lo = div_dn(W_ONE * W_ONE, W_ONE - a_lo);
    if (kap_lo >= c_lo) return v_cp;
    u128 p0_kap = W_ONE - mul_up_W(kap_lo, inv_p_hi);
    u128 v_kap = mul_dn_W(p0_kap, d_arr[h]) + mul_dn_W(kap_lo, sum_hi);
    return (v_kap < v_cp) ? v_kap : v_cp;
}

static void step_u_exact(u128 *u_p, u128 *u_m, u128 *tmp_p, u128 *tmp_m, int max_h, int p, uint32_t dn, u128 Cp_num, u128 Cp_den) {
    u128 th_hi = div_up((u128)(p - 1) * dn * U_ONE, D_DEN) + (Cp_num ? div_up((u128)(p - 1) * Cp_num * U_ONE, Cp_den) : 0);
    if (th_hi >= (u128)max_h * U_ONE) { fprintf(stderr, "FATAL: step_u_exact th_hi >= max_h=%d at p=%d!\n", max_h, p); exit(2); }
    u128 th_lo = div_dn((u128)(p - 1) * dn * U_ONE, D_DEN) + (Cp_num ? div_dn((u128)(p - 1) * Cp_num * U_ONE, Cp_den) : 0);
    u128 c_hi = c_hi_W(dn), c_lo = c_lo_W(dn);
    u128 cop_hi = div_up(W_ONE * D_DEN, (u128)(p - 1) * (D_DEN - dn));
    u128 cop_lo = div_dn(W_ONE * D_DEN, (u128)(p - 1) * (D_DEN - dn));
    u128 p1_hi = W_ONE - div_dn(c_lo, (u128)p);
    u128 p1_lo = W_ONE - div_up(c_hi, (u128)p);
    u128 pk_hi[11], pk_lo[11], denom = (u128)p;
    for (int k = 2; k <= 10; k++) {
        denom *= (u128)p;
        pk_hi[k] = div_up(c_hi * (u128)(p - 1), denom);
        pk_lo[k] = div_dn(c_lo * (u128)(p - 1), denom);
    }
    u128 tail_hi = div_up(c_hi, denom);
    u128 u_max_p = 0; for (int h = 1; h <= max_h; h++) if (u_p[h] > u_max_p) u_max_p = u_p[h];
    for (int h = 1; h <= max_h; h++) {
        u128 hU = (u128)h * U_ONE;
        u128 loc_p = (th_hi > hU) ? mul_up_W(th_hi - hU, cop_hi) : 0;
        u128 loc_m = (th_lo > hU) ? mul_dn_W(th_lo - hU, cop_lo) : 0;
        u128 acc_p = loc_p + mul_up_W(p1_hi, u_p[h]);
        u128 acc_m = loc_m + mul_dn_W(p1_lo, u_m[h]);
        for (int k = 2; k <= 10; k++) {
            long long kh = (long long)k * h;
            if (kh > max_h) break;
            if (u_p[kh]) acc_p += mul_up_W(pk_hi[k], u_p[kh]);
            if (u_m[kh]) acc_m += mul_dn_W(pk_lo[k], u_m[kh]);
        }
        if (11LL * h <= max_h && u_max_p) acc_p += mul_up_W(tail_hi, u_max_p);
        tmp_p[h] = acc_p; tmp_m[h] = acc_m;
    }
    memcpy(u_p + 1, tmp_p + 1, max_h * sizeof(u128));
    memcpy(u_m + 1, tmp_m + 1, max_h * sizeof(u128));
}

typedef struct { uint16_t w; uint8_t lam; u128 prob_lo; } WLInt;
typedef struct { int off, cnt; } WLSlice;
static WLInt *g_wl_buf = NULL; static WLSlice *g_wl_idx = NULL;
static int g_W_bound[192][128][13];

static inline u128 eval_wmid_diff_int(const u128 *cdf, const u128 *ew, u128 h, u128 qm1, u128 thrW, int m) {
    u128 eall = ew[g_nsm64 - 1];
    u128 x0 = (thrW * qm1) / (W_ONE * (u128)m * h);
    if (x0 >= 64) return 0;
    u128 x1 = (thrW * qm1) / (W_ONE * (u128)(m - 1) * h);
    int k0 = sm7_le64[(int)x0];
    int k1 = (x1 >= 64) ? g_nsm64 : sm7_le64[(int)x1];
    u128 c0 = (k0 > 0) ? cdf[k0 - 1] : 0, e0 = (k0 > 0) ? ew[k0 - 1] : 0;
    u128 c1 = (k1 > 0) ? cdf[k1 - 1] : 0, e1 = (k1 > 0) ? ew[k1 - 1] : 0;
    u128 r1_pos = ((e1 - e0) * (u128)m * h) / qm1;
    u128 r1_neg = mul_up_W(thrW, c1 - c0);
    u128 r1 = (r1_pos > r1_neg) ? (r1_pos - r1_neg) : 0;
    u128 r2 = ((eall - e1) * h) / qm1;
    return r1 + r2;
}

// Grouping for exact Part 5C deduplication:
//   - For n <= R_exact_lim: exact (tau, sig, divs_lt_hmax) groups (min == max!)
//   - For R_exact_lim < n <= smooth_lim (and tau <= tau0_max): (tau, sig) min/max-envelope buckets!
typedef struct {
    int tau, sig, is_exact, rep_i;
    uint64_t hash;
    u128 prob_lo;
    int d1_min[160], d1_max[160], d2_min[160], d2_max[160];
} RGroup;

typedef struct {
    int tau, sig, is_exact, i;
    uint64_t hash;
} RKey;

static int cmp_rkey(const void *a, const void *b) {
    const RKey *x = (const RKey *)a, *y = (const RKey *)b;
    if (x->is_exact != y->is_exact) return x->is_exact - y->is_exact;
    if (x->tau != y->tau) return x->tau - y->tau;
    if (x->sig != y->sig) return x->sig - y->sig;
    if (!x->is_exact) return 0; // pure (tau, sig) bucket!
    if (x->hash < y->hash) return -1;
    if (x->hash > y->hash) return 1;
    int nx = n_div_off[x->i + 1] - n_div_off[x->i];
    int ny = n_div_off[y->i + 1] - n_div_off[y->i];
    if (nx != ny) return nx - ny;
    return memcmp(n_divs + n_div_off[x->i], n_divs + n_div_off[y->i], nx * sizeof(int));
}

static u128 g_alpha_at_pi[160];
static u128 *g_uhi_at_pi_p[160], *g_uhi_at_pi_m[160];
static u128 *g_umid_at_pi_p[160][192], *g_umid_at_pi_m[160][192];

static u128 eval_R_exact_int(int K, int np0, int P_R_idx, uint64_t R_lim, int HD_MAX, int HSIG_D, int tau0_max, uint64_t prob_div, int *out_ngrp) {
    int Psq_idx = np0; while ((long long)primes[Psq_idx] * primes[Psq_idx] <= K) Psq_idx++;
    int P1_idx = Psq_idx; while (primes[P1_idx] <= K / primes[np0]) P1_idx++;
    int cut16_idx = P1_idx; while (primes[cut16_idx] <= K / 16) cut16_idx++;
    int halfK_idx = cut16_idx; while (primes[halfK_idx] <= K / 2) halfK_idx++;
    int n_sq = Psq_idx - np0, n_lt = P1_idx - np0, n_cut16 = cut16_idx - np0;

    int HR = 1;
    for (int idx = halfK_idx; idx < P_R_idx; idx++) {
        int p = primes[idx];
        int th = (int)(((uint64_t)(p - 1) * d_num[idx]) / D_DEN) + 3;
        if (th > HR) HR = th;
    }
    if (HR > HR_MAX) { fprintf(stderr, "HR=%d > HR_MAX=%d!\n", HR, HR_MAX); exit(1); }

    memset(g_u_hi_p, 0, sizeof(g_u_hi_p)); memset(g_u_hi_m, 0, sizeof(g_u_hi_m));
    u128 *tmp_p = (u128*)calloc(HR + 1, sizeof(u128)), *tmp_m = (u128*)calloc(HR + 1, sizeof(u128));
    u128 *d_cur = (u128*)calloc(HD_MAX + 1, sizeof(u128)), *d_nxt = (u128*)calloc(HD_MAX + 1, sizeof(u128));
    u128 alpha_lo = 0;

    // PART 5A: P_R down to K/2
    for (int idx = P_R_idx - 1; idx >= halfK_idx; idx--) {
        int p = primes[idx]; uint32_t dn = d_num[idx];
        int has_C = (p < K) ? 1 : 0;
        u128 dlo = d_lo_W(dn), dhi = d_hi_W(dn), c_lo = c_lo_W(dn), c_hi = c_hi_W(dn);
        u128 p0_cp = W_ONE - div_up(c_hi, (u128)p);
        u128 inv_pm1_hi = div_up(W_ONE, (u128)(p - 1)), inv_pm1_lo = div_dn(W_ONE, (u128)(p - 1));
        u128 inv_p_hi = div_up(W_ONE, (u128)p);
        u128 pk_base[11], denom = (u128)p;
        for (int k = 2; k <= 10; k++) { denom *= (u128)p; pk_base[k] = div_dn(W_ONE * (u128)(p - 1), denom); }
        u128 c_lt = has_C ? div_dn(W_ONE, (u128)p) : 0;
        u128 c_ht = has_C ? inv_p_hi : 0;
        for (int h = 1; h <= HD_MAX; h++) {
            u128 t1h = (u128)h * inv_pm1_hi, t1l = (u128)h * inv_pm1_lo;
            u128 a_hi = (t1h > c_lt) ? (t1h - c_lt) : 0;
            u128 a_lo = (t1l > c_ht) ? (t1l - c_ht) : 0;
            u128 loc = 0;
            if (a_hi < dlo) {
                u128 B_lo = calc_B_fast(alpha_lo, g_u_hi_p, g_u_hi_m, HR, inv_pm1_lo, inv_p_hi, pk_base, h);
                loc = calc_loc_gain(dlo, c_lo, a_hi, B_lo);
            }
            d_nxt[h] = loc + prop_thm3_1d_fast(d_cur, HD_MAX, dhi, c_lo, p0_cp, inv_p_hi, pk_base, a_lo, h);
        }
        memcpy(d_cur + 1, d_nxt + 1, HD_MAX * sizeof(u128));
        alpha_lo = div_dn(c_lo, (u128)(p - 1)) + alpha_lo + mul_dn_W(alpha_lo, div_dn(c_lo, (u128)(p - 1)));
        step_u_exact(g_u_hi_p, g_u_hi_m, tmp_p, tmp_m, HR, p, dn, (u128)has_C, (u128)p);
    }

    // PART 5B: K/2 down to K/16 (192 signatures!)
    fprintf(stderr, "  [R] 5A done (HR=%d)\n", HR);
    u128 **d_sig = (u128**)malloc(192 * sizeof(u128*));
    for (int s = 0; s < 192; s++) {
        memset(g_u_mid_p[s], 0, (HSIG_U + 1) * sizeof(u128));
        memset(g_u_mid_m[s], 0, (HSIG_U + 1) * sizeof(u128));
        d_sig[s] = (u128*)calloc(HSIG_D + 1, sizeof(u128));
        int cp = (HSIG_D < HD_MAX) ? HSIG_D : HD_MAX;
        memcpy(d_sig[s] + 1, d_cur + 1, cp * sizeof(u128));
    }
    u128 *d_sig_nxt = (u128*)calloc(HSIG_D + 1, sizeof(u128));
    for (int idx = halfK_idx - 1; idx >= cut16_idx; idx--) {
        int p = primes[idx]; uint32_t dn = d_num[idx];
        int h1 = (K + p - 1) / p;
        u128 dlo = d_lo_W(dn), dhi = d_hi_W(dn), c_lo = c_lo_W(dn), c_hi = c_hi_W(dn);
        u128 p0_cp = W_ONE - div_up(c_hi, (u128)p);
        u128 inv_pm1_hi = div_up(W_ONE, (u128)(p - 1)), inv_pm1_lo = div_dn(W_ONE, (u128)(p - 1));
        u128 inv_p_hi = div_up(W_ONE, (u128)p);
        u128 pk_base[11], denom = (u128)p;
        for (int k = 2; k <= 10; k++) { denom *= (u128)p; pk_base[k] = div_dn(W_ONE * (u128)(p - 1), denom); }
        for (int s = 0; s < 192; s++) {
            int t = s, e13 = t%2; t/=2; int e11 = t%2; t/=2; int e7 = t%2; t/=2; int e5 = t%2; t/=2; int e3 = t%3; t/=3; int e2 = t;
            int ce13 = (h1>13)?e13:0, ce11 = (h1>11)?e11:0, ce7 = (h1>7)?e7:0, ce5 = (h1>5)?e5:0;
            int ce3 = (h1>9)?e3:((h1>3)?(e3>0):0), ce2 = (h1>8)?e2:((h1>4)?(e2>2?2:e2):((h1>2)?(e2>0):0));
            int cs = (((((ce2*3 + ce3)*2 + ce5)*2 + ce7)*2 + ce11)*2 + ce13); if (cs != s) continue;
            int dcnt = D_sig[s][h1];
            u128 c_lt = div_dn((u128)dcnt * W_ONE, (u128)p), c_ht = div_up((u128)dcnt * W_ONE, (u128)p);
            for (int h = 1; h <= HSIG_D; h++) {
                u128 t1h = (u128)h * inv_pm1_hi, t1l = (u128)h * inv_pm1_lo;
                u128 a_hi = (t1h > c_lt) ? (t1h - c_lt) : 0;
                u128 a_lo = (t1l > c_ht) ? (t1l - c_ht) : 0;
                u128 loc = 0;
                if (a_hi < dlo) {
                    u128 pos = mul_dn_W(alpha_lo, (u128)h * inv_pm1_lo);
                    for (int k = 2; k <= 10; k++) {
                        long long kh = (long long)k * h;
                        u128 um = (kh <= HR ? g_u_hi_m[kh] : 0) + (kh <= HSIG_U ? g_u_mid_m[s][kh] : 0);
                        if (um) pos += mul_dn_W(um << WU_SH, pk_base[k]);
                    }
                    u128 up = (h <= HR ? g_u_hi_p[h] : 0) + (h <= HSIG_U ? g_u_mid_p[s][h] : 0);
                    u128 neg = up ? mul_up_W(up << WU_SH, inv_p_hi) : 0;
                    u128 B_lo = (pos > neg) ? (pos - neg) : 0;
                    loc = calc_loc_gain(dlo, c_lo, a_hi, B_lo);
                }
                d_sig_nxt[h] = loc + prop_thm3_1d_fast(d_sig[s], HSIG_D, dhi, c_lo, p0_cp, inv_p_hi, pk_base, a_lo, h);
            }
            memcpy(d_sig[s] + 1, d_sig_nxt + 1, HSIG_D * sizeof(u128));
            step_u_exact(g_u_mid_p[s], g_u_mid_m[s], tmp_p, tmp_m, HSIG_U, p, dn, (u128)dcnt, (u128)p);
        }
        for (int s = 0; s < 192; s++) {
            int t = s, e13 = t%2; t/=2; int e11 = t%2; t/=2; int e7 = t%2; t/=2; int e5 = t%2; t/=2; int e3 = t%3; t/=3; int e2 = t;
            int ce13 = (h1>13)?e13:0, ce11 = (h1>11)?e11:0, ce7 = (h1>7)?e7:0, ce5 = (h1>5)?e5:0;
            int ce3 = (h1>9)?e3:((h1>3)?(e3>0):0), ce2 = (h1>8)?e2:((h1>4)?(e2>2?2:e2):((h1>2)?(e2>0):0));
            int cs = (((((ce2*3 + ce3)*2 + ce5)*2 + ce7)*2 + ce11)*2 + ce13);
            if (cs != s) {
                memcpy(d_sig[s] + 1, d_sig[cs] + 1, HSIG_D * sizeof(u128));
                memcpy(g_u_mid_p[s] + 1, g_u_mid_p[cs] + 1, HSIG_U * sizeof(u128));
                memcpy(g_u_mid_m[s] + 1, g_u_mid_m[cs] + 1, HSIG_U * sizeof(u128));
            }
        }
        alpha_lo = div_dn(c_lo, (u128)(p - 1)) + alpha_lo + mul_dn_W(alpha_lo, div_dn(c_lo, (u128)(p - 1)));
        {
            u128 p1_hi = W_ONE - div_dn(c_lo, (u128)p), p1_lo = W_ONE - div_up(c_hi, (u128)p);
            u128 pk_hi[11], pk_lo[11], denom = (u128)p;
            for (int k = 2; k <= 10; k++) { denom *= (u128)p; pk_hi[k] = div_up(c_hi*(u128)(p-1), denom); pk_lo[k] = div_dn(c_lo*(u128)(p-1), denom); }
            u128 tail_hi = div_up(c_hi, denom), u_max_p = 0;
            for (int h = 1; h <= HR; h++) if (g_u_hi_p[h] > u_max_p) u_max_p = g_u_hi_p[h];
            for (int h = 1; h <= HR; h++) {
                u128 ap = mul_up_W(p1_hi, g_u_hi_p[h]), am = mul_dn_W(p1_lo, g_u_hi_m[h]);
                for (int k = 2; k <= 10; k++) { long long kh = (long long)k*h; if (kh > HR) break; if (g_u_hi_p[kh]) ap += mul_up_W(pk_hi[k], g_u_hi_p[kh]); if (g_u_hi_m[kh]) am += mul_dn_W(pk_lo[k], g_u_hi_m[kh]); }
                if (11LL*h <= HR && u_max_p) ap += mul_up_W(tail_hi, u_max_p);
                tmp_p[h] = ap; tmp_m[h] = am;
            }
            memcpy(g_u_hi_p + 1, tmp_p + 1, HR * sizeof(u128));
            memcpy(g_u_hi_m + 1, tmp_m + 1, HR * sizeof(u128));
        }
    }
    g_alpha_cut16_lo = alpha_lo;
    fprintf(stderr, "  [R] 5B done\n");
    u128 cur_alpha = g_alpha_cut16_lo;
    for (int pi = n_cut16; pi >= 0; pi--) {
        g_alpha_at_pi[pi] = cur_alpha;
        g_uhi_at_pi_p[pi] = (u128*)malloc((HR + 1) * sizeof(u128));
        g_uhi_at_pi_m[pi] = (u128*)malloc((HR + 1) * sizeof(u128));
        memcpy(g_uhi_at_pi_p[pi], g_u_hi_p, (HR + 1) * sizeof(u128));
        memcpy(g_uhi_at_pi_m[pi], g_u_hi_m, (HR + 1) * sizeof(u128));
        for (int s = 0; s < 192; s++) {
            g_umid_at_pi_p[pi][s] = (u128*)malloc((HSIG_U + 1) * sizeof(u128));
            g_umid_at_pi_m[pi][s] = (u128*)malloc((HSIG_U + 1) * sizeof(u128));
            memcpy(g_umid_at_pi_p[pi][s], g_u_mid_p[s], (HSIG_U + 1) * sizeof(u128));
            memcpy(g_umid_at_pi_m[pi][s], g_u_mid_m[s], (HSIG_U + 1) * sizeof(u128));
        }
        if (pi == 0) break;
        int idx = np0 + pi - 1, p = primes[idx]; uint32_t dn = d_num[idx];
        u128 c_lo = c_lo_W(dn), c_hi = c_hi_W(dn);
        cur_alpha = cur_alpha + mul_dn_W(cur_alpha, div_dn(c_lo, (u128)(p - 1)));
        u128 p1_hi = W_ONE - div_dn(c_lo, (u128)p), p1_lo = W_ONE - div_up(c_hi, (u128)p);
        u128 pk_hi[11], pk_lo[11], denom = (u128)p;
        for (int k = 2; k <= 10; k++) { denom *= (u128)p; pk_hi[k] = div_up(c_hi*(u128)(p-1), denom); pk_lo[k] = div_dn(c_lo*(u128)(p-1), denom); }
        u128 tail_hi = div_up(c_hi, denom);
        u128 u_max_hi = 0; for (int h = 1; h <= HR; h++) if (g_u_hi_p[h] > u_max_hi) u_max_hi = g_u_hi_p[h];
        for (int h = 1; h <= HR; h++) {
            u128 ap = mul_up_W(p1_hi, g_u_hi_p[h]), am = mul_dn_W(p1_lo, g_u_hi_m[h]);
            for (int k = 2; k <= 10; k++) { long long kh = (long long)k*h; if (kh > HR) break; if (g_u_hi_p[kh]) ap += mul_up_W(pk_hi[k], g_u_hi_p[kh]); if (g_u_hi_m[kh]) am += mul_dn_W(pk_lo[k], g_u_hi_m[kh]); }
            if (11LL*h <= HR && u_max_hi) ap += mul_up_W(tail_hi, u_max_hi);
            tmp_p[h] = ap; tmp_m[h] = am;
        }
        memcpy(g_u_hi_p + 1, tmp_p + 1, HR * sizeof(u128));
        memcpy(g_u_hi_m + 1, tmp_m + 1, HR * sizeof(u128));
        for (int s = 0; s < 192; s++) {
            u128 u_max_m = 0; for (int h = 1; h <= HSIG_U; h++) if (g_u_mid_p[s][h] > u_max_m) u_max_m = g_u_mid_p[s][h];
            for (int h = 1; h <= HSIG_U; h++) {
                u128 ap = mul_up_W(p1_hi, g_u_mid_p[s][h]), am = mul_dn_W(p1_lo, g_u_mid_m[s][h]);
                for (int k = 2; k <= 10; k++) { long long kh = (long long)k*h; if (kh > HSIG_U) break; if (g_u_mid_p[s][kh]) ap += mul_up_W(pk_hi[k], g_u_mid_p[s][kh]); if (g_u_mid_m[s][kh]) am += mul_dn_W(pk_lo[k], g_u_mid_m[s][kh]); }
                if (11LL*h <= HSIG_U && u_max_m) ap += mul_up_W(tail_hi, u_max_m);
                tmp_p[h] = ap; tmp_m[h] = am;
            }
            memcpy(g_u_mid_p[s] + 1, tmp_p + 1, HSIG_U * sizeof(u128));
            memcpy(g_u_mid_m[s] + 1, tmp_m + 1, HSIG_U * sizeof(u128));
        }
    }

    static u128 wmid_cdf[160][160][64], wmid_ew[160][160][64];
    for (int pi = 0; pi < n_cut16; pi++) {
        u128 cur[64] = {0}, nxt[64]; cur[0] = W_ONE;
        for (int qi = pi + 1; qi < n_cut16; qi++) {
            u128 cp = 0, ce = 0;
            for (int j = 0; j < g_nsm64; j++) { cp += cur[j]; ce += cur[j] * (u128)sm7[j]; wmid_cdf[pi][qi][j] = cp; wmid_ew[pi][qi][j] = ce; }
            int r = primes[np0 + qi]; u128 cr_hi = c_hi_W(d_num[np0 + qi]), cr_lo = c_lo_W(d_num[np0 + qi]);
            u128 p1 = W_ONE - div_up(cr_hi, (u128)r), pk[6], denom = (u128)r;
            for (int k = 2; k <= 5; k++) { denom *= (u128)r; pk[k] = div_dn(cr_lo * (u128)(r - 1), denom); }
            memset(nxt, 0, g_nsm64 * sizeof(u128));
            for (int j = 0; j < g_nsm64; j++) { if (!cur[j]) continue; nxt[j] += mul_dn_W(cur[j], p1); for (int k = 2; k <= 5; k++) { int nj = sm7_mul[j][k]; if (nj >= 0 && nj < g_nsm64) nxt[nj] += mul_dn_W(cur[j], pk[k]); } }
            memcpy(cur, nxt, g_nsm64 * sizeof(u128));
        }
    }
    for (int s = 0; s < 192; s++) {
        for (int qi = 0; qi < n_lt; qi++) {
            int q = primes[np0 + qi], vals[128], nv = 0;
            for (int ri = 0; ri < qi && ri < n_sq; ri++) { int r = primes[np0 + ri]; if ((long long)q * r >= K) break; int h = (int)(((long long)K + (long long)q * r - 1) / ((long long)q * r)); vals[nv++] = (h > 1) ? D_sig[s][h < 28 ? h : 27] : 0; }
            qsort(vals, nv, sizeof(int), cmp_int_desc);
            int sum = 0; for (int om = 0; om <= 12; om++) { if (om > 0 && om <= nv) sum += vals[om - 1]; g_W_bound[s][qi][om] = sum; }
        }
    }

    if (g_wl_idx) free(g_wl_idx); if (g_wl_buf) free(g_wl_buf);
    size_t nslots = (size_t)192 * (n_sq > 0 ? n_sq : 1) * (n_lt > 0 ? n_lt : 1);
    g_wl_idx = (WLSlice*)calloc(nslots, sizeof(WLSlice));
    size_t cap = 4000000, used = 0;
    g_wl_buf = (WLInt*)malloc(cap * sizeof(WLInt));
    int LMAX = 20;
    u128 *cur2 = (u128*)malloc(g_nsm64 * LMAX * sizeof(u128)), *nxt2 = (u128*)malloc(g_nsm64 * LMAX * sizeof(u128));
    u128 drop_small = W_ONE / 100000000ULL;
    u128 keep_wl = W_ONE / 100000ULL;
    for (int pi = 0; pi < n_sq; pi++) {
        int p = primes[np0 + pi];
        for (int qi = pi + 1; qi < n_lt; qi++) {
            int q = primes[np0 + qi]; if ((long long)p * q >= K) continue;
            int r_split = pi + 1; while (r_split < qi && (long long)q * primes[np0 + r_split] < K) r_split++;
            u128 pmf_hi[64] = {0}, nxt_hi[64]; pmf_hi[0] = W_ONE;
            for (int ri = r_split; ri < qi; ri++) {
                int r = primes[np0 + ri]; u128 cr_hi = c_hi_W(d_num[np0 + ri]), cr_lo = c_lo_W(d_num[np0 + ri]);
                u128 p1 = W_ONE - div_up(cr_hi, (u128)r), pk[6], denom = (u128)r;
                for (int k = 2; k <= 5; k++) { denom *= (u128)r; pk[k] = div_dn(cr_lo * (u128)(r - 1), denom); }
                memset(nxt_hi, 0, g_nsm64 * sizeof(u128));
                for (int j = 0; j < g_nsm64; j++) { if (!pmf_hi[j]) continue; nxt_hi[j] += mul_dn_W(pmf_hi[j], p1); for (int k = 2; k <= 5; k++) { int nj = sm7_mul[j][k]; if (nj >= 0 && nj < g_nsm64) nxt_hi[nj] += mul_dn_W(pmf_hi[j], pk[k]); } }
                memcpy(pmf_hi, nxt_hi, g_nsm64 * sizeof(u128));
            }
            for (int s = 0; s < 192; s++) {
                memset(cur2, 0, g_nsm64 * LMAX * sizeof(u128)); cur2[0] = W_ONE; int ml = 0;
                for (int ri = pi + 1; ri < r_split; ri++) {
                    int r = primes[np0 + ri]; int h_qr = (int)(((long long)K + (long long)q * r - 1) / ((long long)q * r));
                    int add_l = (h_qr > 1) ? D_sig[s][h_qr < 28 ? h_qr : 27] : 0;
                    u128 cr_hi = c_hi_W(d_num[np0 + ri]), cr_lo = c_lo_W(d_num[np0 + ri]);
                    u128 p1 = W_ONE - div_up(cr_hi, (u128)r), pk[6], denom = (u128)r;
                    for (int k = 2; k <= 5; k++) { denom *= (u128)r; pk[k] = div_dn(cr_lo * (u128)(r - 1), denom); }
                    memset(nxt2, 0, g_nsm64 * LMAX * sizeof(u128));
                    int nml = ml + add_l; if (nml >= LMAX) nml = LMAX - 1;
                    for (int j = 0; j < g_nsm64; j++) for (int l = 0; l <= ml; l++) {
                        u128 v = cur2[j * LMAX + l]; if (v < drop_small) continue;
                        nxt2[j * LMAX + l] += mul_dn_W(v, p1);
                        int nl = l + add_l; if (nl >= LMAX) nl = LMAX - 1;
                        for (int k = 2; k <= 5; k++) { int nj = sm7_mul[j][k]; if (nj >= 0 && nj < g_nsm64) nxt2[nj * LMAX + nl] += mul_dn_W(v, pk[k]); }
                    }
                    memcpy(cur2, nxt2, g_nsm64 * LMAX * sizeof(u128)); ml = nml;
                }
                memset(nxt2, 0, g_nsm64 * LMAX * sizeof(u128));
                for (int j1 = 0; j1 < g_nsm64; j1++) {
                    u128 phi = pmf_hi[j1]; if (phi < drop_small) continue; int w1 = sm7[j1];
                    for (int j2 = 0; j2 < g_nsm64; j2++) { int prod = w1 * sm7[j2]; if (prod > 64) break; int nj = sm7_idx[prod]; for (int l = 0; l <= ml; l++) { u128 v = cur2[j2 * LMAX + l]; if (v > drop_small) nxt2[nj * LMAX + l] += mul_dn_W(v, phi); } }
                }
                size_t slot = ((size_t)s * n_sq + pi) * n_lt + qi;
                g_wl_idx[slot].off = (int)used; int cnt = 0;
                for (int j = 0; j < g_nsm64; j++) for (int l = 0; l <= ml; l++) {
                    u128 v = nxt2[j * LMAX + l];
                    if (v > keep_wl) {
                        if (used >= cap) { cap *= 2; g_wl_buf = (WLInt*)realloc(g_wl_buf, cap * sizeof(WLInt)); }
                        g_wl_buf[used].w = (uint16_t)sm7[j]; g_wl_buf[used].lam = (uint8_t)l; g_wl_buf[used].prob_lo = v; used++; cnt++;
                    }
                }
                g_wl_idx[slot].cnt = cnt;
            }
        }
    }
    free(cur2); free(nxt2);

    // Compute d_glob[s][1..HSIG_D]: exact universal Theorem 3 propagation WITH local gains on [p0, K/16)!
    // Uses universal valid bounds:
    //   Cp(n) >= D_sig[s][16]/p (exact since p <= K/16 => ceil(K/p) >= 16!)
    //   For q in [P1, K/16): q*r > K for all r >= p0, so Cp(n) <= (h1-1)/q + (h2-1)/q^2 (universal upper bound!)
    //   For p < P1: kappa_lo = 1 (universal lower bound on kappa_p(Z_p) >= 1!)
    // Valid for EVERY smooth n (any n, any tau0 <= HSIG_D) with signature s, in O(1) lookup!
    u128 **d_glob = (u128**)malloc(192 * sizeof(u128*));
    u128 **ug_p = (u128**)malloc(192 * sizeof(u128*));
    u128 **ug_m = (u128**)malloc(192 * sizeof(u128*));
    for (int s = 0; s < 192; s++) {
        d_glob[s] = (u128*)malloc((HSIG_D + 1) * sizeof(u128));
        memcpy(d_glob[s], d_sig[s], (HSIG_D + 1) * sizeof(u128));
        ug_p[s] = (u128*)calloc(HSIG_U + 1, sizeof(u128));
        ug_m[s] = (u128*)calloc(HSIG_U + 1, sizeof(u128));
    }
    u128 al_glob = 0;
    for (int pi = n_cut16 - 1; pi >= 0; pi--) {
        int idx = np0 + pi, p = primes[idx]; uint32_t dn = d_num[idx];
        u128 dlo = d_lo_W(dn), dhi = d_hi_W(dn), c_lo = c_lo_W(dn), c_hi = c_hi_W(dn);
        u128 p0_1 = W_ONE - div_up(W_ONE, (u128)p);
        u128 p0_cp = W_ONE - div_up(c_hi, (u128)p);
        u128 inv_pm1_hi = div_up(W_ONE, (u128)(p - 1)), inv_pm1_lo = div_dn(W_ONE, (u128)(p - 1));
        u128 inv_p_hi = div_up(W_ONE, (u128)p);
        u128 pk_base[11], denom = (u128)p;
        for (int k = 2; k <= 10; k++) { denom *= (u128)p; pk_base[k] = div_dn(W_ONE * (u128)(p - 1), denom); }
        int h1 = (K + p - 1) / p, h2 = (int)(((long long)K + (long long)p * p - 1) / ((long long)p * p));
        u128 Cp_max_hi = div_up((u128)(h1 - 1) * W_ONE, (u128)p) + (h2 > 1 ? div_up((u128)(h2 - 1) * W_ONE, (u128)p * p) : 0);
        u128 tot_al = g_alpha_at_pi[pi + 1] + al_glob;
        for (int s = 0; s < 192; s++) {
            const u128 *cur = d_glob[s];
            u128 Cp_lo_s = div_dn((u128)D_sig[s][16] * W_ONE, (u128)p);
            for (int h = 1; h <= HSIG_D; h++) {
                u128 t1h = (u128)h * inv_pm1_hi, t1l = (u128)h * inv_pm1_lo;
                u128 a_hi = (t1h > Cp_lo_s) ? (t1h - Cp_lo_s) : 0;
                u128 loc = 0;
                if (a_hi < dlo) {
                    u128 pos = mul_dn_W(tot_al, (u128)h * inv_pm1_lo);
                    for (int k = 2; k <= 10; k++) {
                        long long kh = (long long)k * h;
                        u128 um = (kh <= HR ? g_uhi_at_pi_m[pi + 1][kh] : 0)
                                + (kh <= HSIG_U ? g_umid_at_pi_m[pi + 1][s][kh] + ug_m[s][kh] : 0);
                        if (um) pos += mul_dn_W(um << WU_SH, pk_base[k]);
                    }
                    u128 up = (h <= HR ? g_uhi_at_pi_p[pi + 1][h] : 0)
                            + (h <= HSIG_U ? g_umid_at_pi_p[pi + 1][s][h] + ug_p[s][h] : 0);
                    u128 neg = up ? mul_up_W(up << WU_SH, inv_p_hi) : 0;
                    u128 B_lo = (pos > neg) ? (pos - neg) : 0;
                    loc = calc_loc_gain(dlo, c_lo, a_hi, B_lo);
                }
                u128 sum_hi = 0;
                for (int k = 2; k <= 6; k++) { long long kh = (long long)k * h; if (kh > HSIG_D) break; if (cur[kh]) sum_hi += mul_dn_W(cur[kh], pk_base[k]); }
                u128 vcp = mul_dn_W(p0_cp, cur[h]) + mul_dn_W(c_lo, sum_hi);
                u128 vprop = vcp;
                if (pi >= n_lt) {
                    u128 a_lo = (t1l > Cp_max_hi) ? (t1l - Cp_max_hi) : 0;
                    if (a_lo < dhi) {
                        u128 kap_lo = div_dn(W_ONE * W_ONE, W_ONE - a_lo);
                        if (kap_lo < c_lo) {
                            u128 vk = mul_dn_W(W_ONE - mul_up_W(kap_lo, inv_p_hi), cur[h]) + mul_dn_W(kap_lo, sum_hi);
                            if (vk < vprop) vprop = vk;
                        }
                    }
                } else {
                    u128 v1 = mul_dn_W(p0_1, cur[h]) + sum_hi;
                    if (v1 < vprop) vprop = v1;
                }
                d_sig_nxt[h] = loc + vprop;
            }
            memcpy(d_glob[s] + 1, d_sig_nxt + 1, HSIG_D * sizeof(u128));
        }
        // Update al_glob, ug_p, ug_m: add local term ONLY for pi >= n_lt (q in [P1, K/16)), pure K_c for pi < n_lt!
        u128 p1_hi = W_ONE - div_dn(c_lo, (u128)p), p1_lo = W_ONE - div_up(c_hi, (u128)p);
        u128 pk_hi[11], pk_lo[11], d3 = (u128)p;
        for (int k = 2; k <= 10; k++) { d3 *= (u128)p; pk_hi[k] = div_up(c_hi*(u128)(p-1), d3); pk_lo[k] = div_dn(c_lo*(u128)(p-1), d3); }
        u128 tail_hi = div_up(c_hi, d3);
        if (pi >= n_lt) {
            al_glob = div_dn(c_lo, (u128)(p - 1)) + al_glob + mul_dn_W(al_glob, div_dn(c_lo, (u128)(p - 1)));
            u128 th_hi_all = div_up((u128)(p - 1) * dn * U_ONE, D_DEN) + (((u128)(p - 1) * Cp_max_hi + ((1ULL << WU_SH) - 1)) >> WU_SH);
            if (th_hi_all >= (u128)HSIG_U * U_ONE) { fprintf(stderr, "FATAL: glob th_hi >= HSIG_U at p=%d!\n", p); exit(2); }
            u128 cop_hi = div_up(W_ONE * D_DEN, (u128)(p - 1) * (D_DEN - dn));
            u128 cop_lo = div_dn(W_ONE * D_DEN, (u128)(p - 1) * (D_DEN - dn));
            for (int s = 0; s < 192; s++) {
                u128 th_lo_s = div_dn((u128)(p - 1) * dn * U_ONE, D_DEN) + div_dn((u128)(p - 1) * (u128)D_sig[s][16] * U_ONE, (u128)p);
                u128 u_max_g = 0; for (int h = 1; h <= HSIG_U; h++) if (ug_p[s][h] > u_max_g) u_max_g = ug_p[s][h];
                for (int h = 1; h <= HSIG_U; h++) {
                    u128 hU = (u128)h * U_ONE;
                    u128 lp = (th_hi_all > hU) ? mul_up_W(th_hi_all - hU, cop_hi) : 0;
                    u128 lm = (th_lo_s > hU) ? mul_dn_W(th_lo_s - hU, cop_lo) : 0;
                    u128 ap = lp + mul_up_W(p1_hi, ug_p[s][h]), am = lm + mul_dn_W(p1_lo, ug_m[s][h]);
                    for (int k = 2; k <= 10; k++) { long long kh = (long long)k*h; if (kh > HSIG_U) break; if (ug_p[s][kh]) ap += mul_up_W(pk_hi[k], ug_p[s][kh]); if (ug_m[s][kh]) am += mul_dn_W(pk_lo[k], ug_m[s][kh]); }
                    if (11LL*h <= HSIG_U && u_max_g) ap += mul_up_W(tail_hi, u_max_g);
                    tmp_p[h] = ap; tmp_m[h] = am;
                }
                memcpy(ug_p[s] + 1, tmp_p + 1, HSIG_U * sizeof(u128));
                memcpy(ug_m[s] + 1, tmp_m + 1, HSIG_U * sizeof(u128));
            }
        } else {
            al_glob = al_glob + mul_dn_W(al_glob, div_dn(c_lo, (u128)(p - 1)));
            for (int s = 0; s < 192; s++) {
                u128 u_max_g = 0; for (int h = 1; h <= HSIG_U; h++) if (ug_p[s][h] > u_max_g) u_max_g = ug_p[s][h];
                for (int h = 1; h <= HSIG_U; h++) {
                    u128 ap = mul_up_W(p1_hi, ug_p[s][h]), am = mul_dn_W(p1_lo, ug_m[s][h]);
                    for (int k = 2; k <= 10; k++) { long long kh = (long long)k*h; if (kh > HSIG_U) break; if (ug_p[s][kh]) ap += mul_up_W(pk_hi[k], ug_p[s][kh]); if (ug_m[s][kh]) am += mul_dn_W(pk_lo[k], ug_m[s][kh]); }
                    if (11LL*h <= HSIG_U && u_max_g) ap += mul_up_W(tail_hi, u_max_g);
                    tmp_p[h] = ap; tmp_m[h] = am;
                }
                memcpy(ug_p[s] + 1, tmp_p + 1, HSIG_U * sizeof(u128));
                memcpy(ug_m[s] + 1, tmp_m + 1, HSIG_U * sizeof(u128));
            }
        }
    }
    for (int s = 0; s < 192; s++) { free(ug_p[s]); free(ug_m[s]); } free(ug_p); free(ug_m);

    // 3-Tier R:
    //   Tier 1 (n <= R_lim, tau <= tau0_max): exact (tau, sig, divs) Part 5C DP
    //   Tier 2 (n > R_lim,  tau <= tau0_max): exact (tau, sig) min/max Cp-envelope Part 5C DP
    //   Tier 3 (tau0_max < tau <= HSIG_D):    exact universal O(1) d_glob[sig][tau]!!
    u128 R_tot = 0, R_glob_part = 0;
    RKey *rkeys = (RKey*)malloc(nslist * sizeof(RKey));
    int nrraw = 0;
    for (int i = 0; i < nslist; i++) {
        if (slist[i].tau <= tau0_max) {
            int is_ex = (slist[i].n <= R_lim) ? 1 : 0;
            uint64_t hsh = 0;
            if (is_ex) {
                hsh = 1469598103934665603ULL;
                const int *dv = n_divs + n_div_off[i]; int nd = n_div_off[i + 1] - n_div_off[i];
                for (int k = 0; k < nd; k++) { hsh ^= (uint64_t)dv[k]; hsh *= 1099511628211ULL; }
            }
            rkeys[nrraw].tau = slist[i].tau; rkeys[nrraw].sig = slist[i].sig;
            rkeys[nrraw].is_exact = is_ex; rkeys[nrraw].i = i; rkeys[nrraw].hash = hsh;
            nrraw++;
        } else if (slist[i].tau <= HSIG_D) {
            R_glob_part += mul_dn_W(slist[i].prob_lo, d_glob[slist[i].sig][slist[i].tau]);
        }
    }
    R_tot += R_glob_part;
    qsort(rkeys, nrraw, sizeof(RKey), cmp_rkey);
    int gcap = 16384, ngrp = 0;
    RGroup *rgrps = (RGroup*)malloc(gcap * sizeof(RGroup));
    int tmp_d1[160], tmp_d2[160];
    for (int k = 0; k < nrraw; k++) {
        int i = rkeys[k].i;
        const int *divs = n_divs + n_div_off[i]; int nd = n_div_off[i + 1] - n_div_off[i];
        int ptr1 = 0, ptr2 = 0;
        for (int pi = n_cut16 - 1; pi >= 0; pi--) {
            int p = primes[np0 + pi], h1 = (K + p - 1) / p, h2 = (int)(((long long)K + (long long)p * p - 1) / ((long long)p * p));
            while (ptr1 < nd && divs[ptr1] < h1) ptr1++; while (ptr2 < nd && divs[ptr2] < h2) ptr2++;
            tmp_d1[pi] = ptr1; tmp_d2[pi] = (h2 > 1) ? ptr2 : 0;
        }
        if (k > 0 && cmp_rkey(&rkeys[k - 1], &rkeys[k]) == 0) {
            RGroup *g = &rgrps[ngrp - 1];
            g->prob_lo += slist[i].prob_lo;
            if (!g->is_exact) {
                for (int pi = 0; pi < n_cut16; pi++) {
                    if (tmp_d1[pi] < g->d1_min[pi]) g->d1_min[pi] = tmp_d1[pi];
                    if (tmp_d1[pi] > g->d1_max[pi]) g->d1_max[pi] = tmp_d1[pi];
                    if (tmp_d2[pi] < g->d2_min[pi]) g->d2_min[pi] = tmp_d2[pi];
                    if (tmp_d2[pi] > g->d2_max[pi]) g->d2_max[pi] = tmp_d2[pi];
                }
            }
        } else {
            if (ngrp >= gcap) { gcap *= 2; rgrps = (RGroup*)realloc(rgrps, gcap * sizeof(RGroup)); }
            RGroup *g = &rgrps[ngrp++];
            g->tau = rkeys[k].tau; g->sig = rkeys[k].sig; g->is_exact = rkeys[k].is_exact;
            g->rep_i = i; g->hash = rkeys[k].hash; g->prob_lo = slist[i].prob_lo;
            for (int pi = 0; pi < n_cut16; pi++) {
                g->d1_min[pi] = g->d1_max[pi] = tmp_d1[pi];
                g->d2_min[pi] = g->d2_max[pi] = tmp_d2[pi];
            }
        }
    }
    free(rkeys);
    // Filter low-mass groups straight to O(1) d_glob!
    u128 p_cut = prob_div ? (W_ONE / (u128)prob_div) : 0;
    int ngrp_kept = 0;
    for (int g = 0; g < ngrp; g++) {
        if (rgrps[g].prob_lo < p_cut) {
            if (rgrps[g].tau <= HSIG_D) R_glob_part += mul_dn_W(rgrps[g].prob_lo, d_glob[rgrps[g].sig][rgrps[g].tau]);
        } else {
            rgrps[ngrp_kept++] = rgrps[g];
        }
    }
    R_tot = R_glob_part;
    ngrp = ngrp_kept;
    *out_ngrp = ngrp;
    fprintf(stderr, "  [R] 3-tier ready (ngrp=%d kept of %d smooth, p_cut=1/%llu, R_tier3=%.6f)\n",
            ngrp, nrraw, (unsigned long long)prob_div, (double)R_glob_part / (double)W_ONE);
    u128 d_H0, d_H1[28][4], d_H2[MAX_C], d_H2_nxt[MAX_C];
    u128 snap_d[96][MAX_C], snap_up[96][MAX_C], snap_um[96][MAX_C], snap_al[96];
    u128 d_H1_work[MAX_C], up_work[MAX_C], um_work[MAX_C], up_nxt[MAX_C], um_nxt[MAX_C];
    u128 p1_up[128][MAX_C], p1_um[128][MAX_C], p1_al[128];

    for (int g = 0; g < ngrp; g++) {
        int tau0 = rgrps[g].tau, sig = rgrps[g].sig; u128 prob_lo = rgrps[g].prob_lo;
        const int *Cp_d1_min = rgrps[g].d1_min, *Cp_d1_max = rgrps[g].d1_max;
        const int *Cp_d2_min = rgrps[g].d2_min, *Cp_d2_max = rgrps[g].d2_max;
        u128 d_n[MAX_C], d_n_nxt[MAX_C], u_lp[MAX_C] = {0}, u_lm[MAX_C] = {0}, al_loc = 0;
        for (int j = 0; j < nsmC; j++) {
            long long h = (long long)tau0 * sm7[j];
            d_n[j] = (h <= HSIG_D) ? d_sig[sig][h] : 0;
        }
        int n_mid = n_lt - n_sq;
        for (int pi = n_cut16 - 1; pi >= n_sq; pi--) {
            if (pi == n_lt - 1) {
                memcpy(snap_d[n_mid], d_n, nsmC * sizeof(u128));
                memcpy(snap_up[n_mid], u_lp, nsmC * sizeof(u128));
                memcpy(snap_um[n_mid], u_lm, nsmC * sizeof(u128));
                snap_al[n_mid] = al_loc;
            }
            int p = primes[np0 + pi]; uint32_t dn = d_num[np0 + pi];
            u128 dlo = d_lo_W(dn), dhi = d_hi_W(dn);
            u128 c_lo = c_lo_W(dn), c_hi = c_hi_W(dn);
            u128 p0_cp = W_ONE - div_up(c_hi, (u128)p);
            u128 pk_base[6], denom = (u128)p;
            for (int k = 2; k <= 5; k++) { denom *= (u128)p; pk_base[k] = div_dn(W_ONE * (u128)(p - 1), denom); }
            u128 Cp_lo = div_dn((u128)Cp_d1_min[pi] * W_ONE, (u128)p) + (Cp_d2_min[pi] ? div_dn((u128)Cp_d2_min[pi] * W_ONE, (u128)p * p) : 0);
            u128 Cp_hi = div_up((u128)Cp_d1_max[pi] * W_ONE, (u128)p) + (Cp_d2_max[pi] ? div_up((u128)Cp_d2_max[pi] * W_ONE, (u128)p * p) : 0);

            for (int j = 0; j < nsmC; j++) {
                int w = sm7[j]; long long h = (long long)tau0 * w;
                u128 t1h = div_up((u128)h * W_ONE, (u128)(p - 1)), t1l = div_dn((u128)h * W_ONE, (u128)(p - 1));
                u128 a_hi = (t1h > Cp_lo) ? (t1h - Cp_lo) : 0;
                u128 a_lo = (t1l > Cp_hi) ? (t1l - Cp_hi) : 0;
                u128 loc = 0;
                if (a_hi < dlo) {
                    u128 tot_al = g_alpha_at_pi[pi + 1] + al_loc;
                    u128 pos = (tot_al * (u128)h) / (u128)(p - 1), d2 = (u128)p;
                    for (int k = 2; k <= 10; k++) {
                        d2 *= (u128)p; long long kh = (long long)k * h;
                        int nj = smC_mul[j][k];
                        u128 um = (kh <= HR ? g_uhi_at_pi_m[pi + 1][kh] : 0)
                                + (kh <= HSIG_U ? g_umid_at_pi_m[pi + 1][sig][kh] : 0)
                                + (nj >= 0 ? u_lm[nj] : 0);
                        if (um) pos += ((um << WU_SH) * (u128)(p - 1)) / d2;
                    }
                    u128 up = (h <= HR ? g_uhi_at_pi_p[pi + 1][h] : 0)
                            + (h <= HSIG_U ? g_umid_at_pi_p[pi + 1][sig][h] : 0)
                            + u_lp[j];
                    u128 neg = div_up(up << WU_SH, (u128)p);
                    u128 B_lo = (pos > neg) ? (pos - neg) : 0;
                    loc = calc_loc_gain(dlo, c_lo, a_hi, B_lo);
                }
                u128 kap_lo = (a_lo < dhi) ? div_dn(W_ONE * W_ONE, W_ONE - a_lo) : c_lo;
                if (kap_lo > c_lo) kap_lo = c_lo;
                u128 sum_hi = 0;
                for (int k = 2; k <= 5; k++) { int nj = smC_mul[j][k]; if (nj >= 0) sum_hi += mul_dn_W(pk_base[k], d_n[nj]); }
                u128 v_kap = mul_dn_W(W_ONE - div_up(kap_lo, (u128)p), d_n[j]) + mul_dn_W(kap_lo, sum_hi);
                u128 v_cp  = mul_dn_W(p0_cp, d_n[j]) + mul_dn_W(c_lo, sum_hi);
                d_n_nxt[j] = loc + (v_kap < v_cp ? v_kap : v_cp);
            }
            memcpy(d_n, d_n_nxt, nsmC * sizeof(u128));
            al_loc = div_dn(c_lo, (u128)(p - 1)) + al_loc + mul_dn_W(al_loc, div_dn(c_lo, (u128)(p - 1)));
            u128 th_hi = div_up((u128)(p - 1) * dn * U_ONE, D_DEN) + (((u128)(p - 1) * Cp_hi + ((1ULL << WU_SH) - 1)) >> WU_SH);
            if (th_hi >= 512ULL * U_ONE) { fprintf(stderr, "FATAL: loc th_hi >= 512 at p=%d!\n", p); exit(2); }
            u128 th_lo = div_dn((u128)(p - 1) * dn * U_ONE, D_DEN) + (((u128)(p - 1) * Cp_lo) >> WU_SH);
            u128 p1h = W_ONE - div_dn(c_lo, (u128)p), p1l = W_ONE - div_up(c_hi, (u128)p);
            u128 pkh[11], pkl[11], d3 = (u128)p;
            for (int k = 2; k <= 10; k++) { d3 *= (u128)p; pkh[k] = div_up(c_hi * (u128)(p - 1), d3); pkl[k] = div_dn(c_lo * (u128)(p - 1), d3); }
            u128 tail_h = div_up(c_hi, d3);
            u128 u_max_l = 0; for (int j = 0; j < nsmC; j++) if (u_lp[j] > u_max_l) u_max_l = u_lp[j];
            for (int j = 0; j < nsmC; j++) {
                long long h = (long long)tau0 * sm7[j];
                if (h >= 512) { up_nxt[j] = um_nxt[j] = 0; continue; }
                u128 hU = (u128)h * U_ONE;
                u128 lp = (th_hi > hU) ? div_up((th_hi - hU) * D_DEN, (u128)(p - 1) * (D_DEN - dn)) : 0;
                u128 lm = (th_lo > hU) ? div_dn((th_lo - hU) * D_DEN, (u128)(p - 1) * (D_DEN - dn)) : 0;
                u128 ap = lp + mul_up_W(p1h, u_lp[j]), am = lm + mul_dn_W(p1l, u_lm[j]);
                for (int k = 2; k <= 10; k++) { int nj = smC_mul[j][k]; if (nj >= 0) { if (u_lp[nj]) ap += mul_up_W(pkh[k], u_lp[nj]); if (u_lm[nj]) am += mul_dn_W(pkl[k], u_lm[nj]); } }
                if (11LL * h < 512 && u_max_l) ap += mul_up_W(tail_h, u_max_l);
                up_nxt[j] = ap; um_nxt[j] = am;
            }
            memcpy(u_lp, up_nxt, nsmC * sizeof(u128)); memcpy(u_lm, um_nxt, nsmC * sizeof(u128));
            if (pi < n_lt) {
                memcpy(snap_d[pi - n_sq], d_n, nsmC * sizeof(u128));
                memcpy(snap_up[pi - n_sq], u_lp, nsmC * sizeof(u128));
                memcpy(snap_um[pi - n_sq], u_lm, nsmC * sizeof(u128));
                snap_al[pi - n_sq] = al_loc;
            }
        }
        d_H0 = snap_d[0][0];

        {
            u128 al_c = snap_al[n_mid];
            memcpy(up_work, snap_up[n_mid], nsmC * sizeof(u128));
            memcpy(um_work, snap_um[n_mid], nsmC * sizeof(u128));
            for (int pi = n_lt; pi >= 0; pi--) {
                p1_al[pi] = al_c;
                memcpy(p1_up[pi], up_work, nsmC * sizeof(u128));
                memcpy(p1_um[pi], um_work, nsmC * sizeof(u128));
                if (pi == 0) break;
                int p = primes[np0 + pi - 1]; uint32_t dn = d_num[np0 + pi - 1];
                u128 c_lo = c_lo_W(dn), c_hi = c_hi_W(dn);
                al_c = al_c + mul_dn_W(al_c, div_dn(c_lo, (u128)(p - 1)));
                u128 p1h = W_ONE - div_dn(c_lo, (u128)p), p1l = W_ONE - div_up(c_hi, (u128)p);
                u128 pkh[11], pkl[11], d3 = (u128)p;
                for (int k = 2; k <= 10; k++) { d3 *= (u128)p; pkh[k] = div_up(c_hi*(u128)(p-1), d3); pkl[k] = div_dn(c_lo*(u128)(p-1), d3); }
                u128 tail_h = div_up(c_hi, d3);
                u128 u_max_w = 0; for (int j = 0; j < nsmC; j++) if (up_work[j] > u_max_w) u_max_w = up_work[j];
                for (int j = 0; j < nsmC; j++) {
                    long long h = (long long)tau0 * sm7[j];
                    if (h >= 512) { up_nxt[j] = um_nxt[j] = 0; continue; }
                    u128 ap = mul_up_W(p1h, up_work[j]), am = mul_dn_W(p1l, um_work[j]);
                    for (int k = 2; k <= 10; k++) { int nj = smC_mul[j][k]; if (nj >= 0) { if (up_work[nj]) ap += mul_up_W(pkh[k], up_work[nj]); if (um_work[nj]) am += mul_dn_W(pkl[k], um_work[nj]); } }
                    if (11LL * h < 512 && u_max_w) ap += mul_up_W(tail_h, u_max_w);
                    up_nxt[j] = ap; um_nxt[j] = am;
                }
                memcpy(up_work, up_nxt, nsmC * sizeof(u128)); memcpy(um_work, um_nxt, nsmC * sizeof(u128));
            }
        }

        for (int ri = 0; ri < n_sq; ri++) {
            int r = primes[np0 + ri], top_mi = 0;
            while (top_mi < n_mid && (long long)r * primes[Psq_idx + top_mi] < K) top_mi++;
            int h1_lim = g_nsm64;
            memcpy(d_H1_work, snap_d[top_mi], h1_lim * sizeof(u128));
            memcpy(up_work, snap_up[top_mi], h1_lim * sizeof(u128));
            memcpy(um_work, snap_um[top_mi], h1_lim * sizeof(u128));
            u128 al_w = snap_al[top_mi];
            for (int mi = top_mi - 1; mi >= 0; mi--) {
                int pi = n_sq + mi, p = primes[np0 + pi]; uint32_t dn = d_num[np0 + pi];
                u128 dlo = d_lo_W(dn), dhi = d_hi_W(dn);
                u128 c_lo = c_lo_W(dn), c_hi = c_hi_W(dn), p0_cp = W_ONE - div_up(c_hi, (u128)p);
                u128 pk_base[6], denom = (u128)p;
                for (int k = 2; k <= 5; k++) { denom *= (u128)p; pk_base[k] = div_dn(W_ONE * (u128)(p - 1), denom); }
                int h_pr = (int)(((long long)K + (long long)p * r - 1) / ((long long)p * r));
                int lam_cnt = (h_pr > 1) ? D_sig[sig][h_pr < 28 ? h_pr : 27] : 0;
                u128 Cp_lo = div_dn((u128)(Cp_d1_min[pi] + lam_cnt) * W_ONE, (u128)p) + (Cp_d2_min[pi] ? div_dn((u128)Cp_d2_min[pi] * W_ONE, (u128)p * p) : 0);
                u128 Cp_hi = div_up((u128)(Cp_d1_max[pi] + lam_cnt) * W_ONE, (u128)p) + (Cp_d2_max[pi] ? div_up((u128)Cp_d2_max[pi] * W_ONE, (u128)p * p) : 0);
                for (int j = 0; j < h1_lim; j++) {
                    int w = sm7[j]; long long h = (long long)tau0 * w;
                    u128 t1h = div_up((u128)h * W_ONE, (u128)(p - 1)), t1l = div_dn((u128)h * W_ONE, (u128)(p - 1));
                    u128 a_hi = (t1h > Cp_lo) ? (t1h - Cp_lo) : 0, a_lo = (t1l > Cp_hi) ? (t1l - Cp_hi) : 0;
                    u128 loc = 0;
                    if (a_hi < dlo) {
                        u128 tot_al = g_alpha_at_pi[pi + 1] + al_w;
                        u128 pos = (tot_al * (u128)h) / (u128)(p - 1), d2 = (u128)p;
                        for (int k = 2; k <= 10; k++) { d2 *= (u128)p; long long kh = (long long)k*h; int nj = smC_mul[j][k]; u128 um = (kh<=HR?g_uhi_at_pi_m[pi+1][kh]:0)+(kh<=HSIG_U?g_umid_at_pi_m[pi+1][sig][kh]:0)+((nj>=0&&nj<h1_lim)?um_work[nj]:0); if (um) pos += ((um<<WU_SH)*(u128)(p-1))/d2; }
                        u128 up = (h<=HR?g_uhi_at_pi_p[pi+1][h]:0)+(h<=HSIG_U?g_umid_at_pi_p[pi+1][sig][h]:0)+up_work[j];
                        u128 neg = div_up(up << WU_SH, (u128)p), B_lo = (pos > neg) ? (pos - neg) : 0;
                        loc = calc_loc_gain(dlo, c_lo, a_hi, B_lo);
                    }
                    u128 kap_lo = (a_lo < dhi) ? div_dn(W_ONE * W_ONE, W_ONE - a_lo) : c_lo;
                    if (kap_lo > c_lo) kap_lo = c_lo;
                    u128 sum_hi = 0;
                    for (int k = 2; k <= 5; k++) { int nj = smC_mul[j][k]; if (nj >= 0 && nj < h1_lim) sum_hi += mul_dn_W(pk_base[k], d_H1_work[nj]); }
                    u128 v_kap = mul_dn_W(W_ONE - div_up(kap_lo, (u128)p), d_H1_work[j]) + mul_dn_W(kap_lo, sum_hi);
                    u128 v_cp  = mul_dn_W(p0_cp, d_H1_work[j]) + mul_dn_W(c_lo, sum_hi);
                    d_n_nxt[j] = loc + (v_kap < v_cp ? v_kap : v_cp);
                }
                memcpy(d_H1_work, d_n_nxt, h1_lim * sizeof(u128));
                al_w = div_dn(c_lo, (u128)(p - 1)) + al_w + mul_dn_W(al_w, div_dn(c_lo, (u128)(p - 1)));
                u128 th_hi = div_up((u128)(p - 1) * dn * U_ONE, D_DEN) + (((u128)(p - 1) * Cp_hi + ((1ULL << WU_SH) - 1)) >> WU_SH);
                if (th_hi >= 512ULL * U_ONE) { fprintf(stderr, "FATAL: H1 th_hi >= 512 at p=%d!\n", p); exit(2); }
                u128 th_lo = div_dn((u128)(p - 1) * dn * U_ONE, D_DEN) + (((u128)(p - 1) * Cp_lo) >> WU_SH);
                u128 p1h = W_ONE - div_dn(c_lo, (u128)p), p1l = W_ONE - div_up(c_hi, (u128)p);
                u128 pkh[11], pkl[11], d3 = (u128)p;
                for (int k = 2; k <= 10; k++) { d3 *= (u128)p; pkh[k] = div_up(c_hi*(u128)(p-1), d3); pkl[k] = div_dn(c_lo*(u128)(p-1), d3); }
                u128 tail_h = div_up(c_hi, d3);
                u128 u_max_w = 0; for (int j = 0; j < h1_lim; j++) if (up_work[j] > u_max_w) u_max_w = up_work[j];
                for (int j = 0; j < h1_lim; j++) {
                    long long h = (long long)tau0 * sm7[j]; if (h >= 512) { up_nxt[j] = um_nxt[j] = 0; continue; }
                    u128 hU = (u128)h * U_ONE;
                    u128 lp = (th_hi > hU) ? div_up((th_hi - hU) * D_DEN, (u128)(p - 1) * (D_DEN - dn)) : 0;
                    u128 lm = (th_lo > hU) ? div_dn((th_lo - hU) * D_DEN, (u128)(p - 1) * (D_DEN - dn)) : 0;
                    u128 ap = lp + mul_up_W(p1h, up_work[j]), am = lm + mul_dn_W(p1l, um_work[j]);
                    for (int k = 2; k <= 10; k++) {
                        int nj = smC_mul[j][k];
                        if (nj >= 0 && nj < h1_lim) { if (up_work[nj]) ap += mul_up_W(pkh[k], up_work[nj]); if (um_work[nj]) am += mul_dn_W(pkl[k], um_work[nj]); }
                        else if (nj >= 0 && (long long)k * h < 512 && u_max_w) { ap += mul_up_W(pkh[k], u_max_w); }
                    }
                    if (11LL * h < 512 && u_max_w) ap += mul_up_W(tail_h, u_max_w);
                    up_nxt[j] = ap; um_nxt[j] = am;
                }
                memcpy(up_work, up_nxt, h1_lim * sizeof(u128)); memcpy(um_work, um_nxt, h1_lim * sizeof(u128));
            }
            for (int ki = 0; ki < 4; ki++) d_H1[ri][ki] = d_H1_work[sm7_idx[ki + 2]];
        }

        int h2_lim = g_nsm64;
        memcpy(d_H2, snap_d[n_mid], h2_lim * sizeof(u128));
        for (int pi = n_lt - 1; pi >= n_sq; pi--) {
            int p = primes[np0 + pi]; uint32_t dn = d_num[np0 + pi];
            u128 dlo = d_lo_W(dn), dhi = d_hi_W(dn);
            u128 c_lo = c_lo_W(dn), c_hi = c_hi_W(dn), p0_cp = W_ONE - div_up(c_hi, (u128)p);
            u128 pk_base[6], denom = (u128)p;
            for (int k = 2; k <= 5; k++) { denom *= (u128)p; pk_base[k] = div_dn(W_ONE * (u128)(p - 1), denom); }
            u128 Cp_lo = div_dn((u128)Cp_d1_min[pi] * W_ONE, (u128)p) + (Cp_d2_min[pi] ? div_dn((u128)Cp_d2_min[pi] * W_ONE, (u128)p * p) : 0);
            for (int j = 0; j < h2_lim; j++) {
                int w = sm7[j], om = sm7_omega[j]; if (om > 12) om = 12;
                long long h = (long long)tau0 * w;
                u128 Cp_hi_H2 = div_up((u128)(Cp_d1_max[pi] + g_W_bound[sig][pi][om]) * W_ONE, (u128)p) + (Cp_d2_max[pi] ? div_up((u128)Cp_d2_max[pi] * W_ONE, (u128)p * p) : 0);
                u128 t1h = div_up((u128)h * W_ONE, (u128)(p - 1)), t1l = div_dn((u128)h * W_ONE, (u128)(p - 1));
                u128 a_hi = (t1h > Cp_lo) ? (t1h - Cp_lo) : 0, a_lo = (t1l > Cp_hi_H2) ? (t1l - Cp_hi_H2) : 0;
                u128 loc = 0;
                if (a_hi < dlo) {
                    u128 pos = ((g_alpha_at_pi[pi + 1] + p1_al[pi + 1]) * (u128)h) / (u128)(p - 1), d2 = (u128)p;
                    for (int k = 2; k <= 10; k++) { d2 *= (u128)p; long long kh = (long long)k*h; int nj = smC_mul[j][k]; u128 um = (kh<=HR?g_uhi_at_pi_m[pi+1][kh]:0)+(kh<=HSIG_U?g_umid_at_pi_m[pi+1][sig][kh]:0)+(nj>=0?p1_um[pi+1][nj]:0); if (um) pos += ((um<<WU_SH)*(u128)(p-1))/d2; }
                    u128 up = (h<=HR?g_uhi_at_pi_p[pi+1][h]:0)+(h<=HSIG_U?g_umid_at_pi_p[pi+1][sig][h]:0)+p1_up[pi+1][j];
                    u128 neg = div_up(up << WU_SH, (u128)p), B_lo = (pos > neg) ? (pos - neg) : 0;
                    loc = calc_loc_gain(dlo, c_lo, a_hi, B_lo);
                }
                u128 kap_lo = (a_lo < dhi) ? div_dn(W_ONE * W_ONE, W_ONE - a_lo) : c_lo;
                if (kap_lo > c_lo) kap_lo = c_lo;
                u128 sum_hi = 0;
                for (int k = 2; k <= 5; k++) { int nj = smC_mul[j][k]; if (nj >= 0 && nj < h2_lim) sum_hi += mul_dn_W(pk_base[k], d_H2[nj]); }
                u128 v_kap = mul_dn_W(W_ONE - div_up(kap_lo, (u128)p), d_H2[j]) + mul_dn_W(kap_lo, sum_hi);
                u128 v_cp  = mul_dn_W(p0_cp, d_H2[j]) + mul_dn_W(c_lo, sum_hi);
                d_H2_nxt[j] = loc + (v_kap < v_cp ? v_kap : v_cp);
            }
            memcpy(d_H2, d_H2_nxt, h2_lim * sizeof(u128));
        }

        for (int pi = n_sq - 1; pi >= 0; pi--) {
            int p = primes[np0 + pi]; uint32_t dn = d_num[np0 + pi];
            u128 dlo = d_lo_W(dn), dhi = d_hi_W(dn);
            u128 c_lo = c_lo_W(dn), c_hi = c_hi_W(dn), p0_cp = W_ONE - div_up(c_hi, (u128)p);
            u128 pk_base[6], denom = (u128)p;
            for (int k = 2; k <= 5; k++) { denom *= (u128)p; pk_base[k] = div_dn(W_ONE * (u128)(p - 1), denom); }
            u128 Cp_lo = div_dn((u128)Cp_d1_min[pi] * W_ONE, (u128)p) + (Cp_d2_min[pi] ? div_dn((u128)Cp_d2_min[pi] * W_ONE, (u128)p * p) : 0);
            u128 Cp_hi = div_up((u128)Cp_d1_max[pi] * W_ONE, (u128)p) + (Cp_d2_max[pi] ? div_up((u128)Cp_d2_max[pi] * W_ONE, (u128)p * p) : 0);

            {
                long long h = (long long)tau0;
                u128 t1h = div_up((u128)h * W_ONE, (u128)(p - 1)), t1l = div_dn((u128)h * W_ONE, (u128)(p - 1));
                u128 a_hi = (t1h > Cp_lo) ? (t1h - Cp_lo) : 0, a_lo = (t1l > Cp_hi) ? (t1l - Cp_hi) : 0;
                u128 loc = 0;
                if (a_hi < dlo) {
                    u128 pos = ((g_alpha_at_pi[pi + 1] + p1_al[pi + 1]) * (u128)h) / (u128)(p - 1), d2 = (u128)p;
                    for (int k = 2; k <= 10; k++) { d2 *= (u128)p; long long kh = (long long)k*h; int nj = smC_mul[0][k]; u128 um = (kh<=HR?g_uhi_at_pi_m[pi+1][kh]:0)+(kh<=HSIG_U?g_umid_at_pi_m[pi+1][sig][kh]:0)+(nj>=0?p1_um[pi+1][nj]:0); if (um) pos += ((um<<WU_SH)*(u128)(p-1))/d2; }
                    u128 up = (h<=HR?g_uhi_at_pi_p[pi+1][h]:0)+(h<=HSIG_U?g_umid_at_pi_p[pi+1][sig][h]:0)+p1_up[pi+1][0];
                    u128 neg = div_up(up << WU_SH, (u128)p), B_lo = (pos > neg) ? (pos - neg) : 0;
                    for (int qi = pi + 1; qi < n_lt; qi++) {
                        int q = primes[np0 + qi]; uint32_t dqn = d_num[np0 + qi]; u128 cq_lo = c_lo_W(dqn), dqhi = d_hi_W(dqn);
                        u128 C0_base = div_up((u128)Cp_d1_max[qi] * W_ONE, (u128)q) + (Cp_d2_max[qi] ? div_up((u128)Cp_d2_max[qi] * W_ONE, (u128)q * q) : 0);
                        if ((long long)p * q < K) {
                            int h_pq = (int)(((long long)K + (long long)p * q - 1) / ((long long)p * q));
                            u128 C1_hi = (h_pq > 1) ? div_up((u128)D_sig[sig][h_pq < 28 ? h_pq : 27] * W_ONE, (u128)q) : 0;
                            size_t slot = ((size_t)sig * n_sq + pi) * n_lt + qi;
                            int off = g_wl_idx[slot].off, cnt = g_wl_idx[slot].cnt;
                            u128 acc_q = 0;
                            for (int e = 0; e < cnt; e++) {
                                u128 b_lo = div_dn((u128)h * g_wl_buf[off + e].w * W_ONE, (u128)(q - 1));
                                if (b_lo < C1_hi) { fprintf(stderr, "FATAL: H0 b_lo < C1_hi!\n"); exit(2); }
                                u128 C0_hi = C0_base + div_up((u128)g_wl_buf[off + e].lam * W_ONE, (u128)q);
                                u128 t0 = b_lo - C1_hi;
                                u128 t1 = (2 * b_lo > C0_hi + C1_hi + dqhi) ? (2 * b_lo - C0_hi - C1_hi - dqhi) : 0;
                                u128 d1_q = (t0 < t1) ? t0 : t1;
                                u128 t2 = (3 * b_lo > C0_hi + C1_hi + dqhi) ? (3 * b_lo - C0_hi - C1_hi - dqhi) : 0;
                                u128 d2_q = (b_lo < t2) ? b_lo : t2;
                                acc_q += mul_dn_W(g_wl_buf[off + e].prob_lo, d1_q / (u128)p + d2_q / ((u128)p * p));
                            }
                            B_lo += mul_dn_W(cq_lo, acc_q);
                        } else {
                            u128 thr = C0_base + dqhi;
                            u128 d1_q = eval_wmid_diff_int(wmid_cdf[pi][qi], wmid_ew[pi][qi], (u128)h, (u128)(q - 1), thr, 2);
                            u128 d2_q = eval_wmid_diff_int(wmid_cdf[pi][qi], wmid_ew[pi][qi], (u128)h, (u128)(q - 1), thr, 3);
                            B_lo += mul_dn_W(cq_lo, d1_q / (u128)p + d2_q / ((u128)p * p));
                        }
                    }
                    loc = calc_loc_gain(dlo, c_lo, a_hi, B_lo);
                }
                u128 kap_lo = (a_lo < dhi) ? div_dn(W_ONE * W_ONE, W_ONE - a_lo) : c_lo;
                if (kap_lo > c_lo) kap_lo = c_lo;
                u128 sum_hi = 0;
                for (int ki = 0; ki < 4; ki++) sum_hi += mul_dn_W(pk_base[ki + 2], d_H1[pi][ki]);
                u128 v_kap = mul_dn_W(W_ONE - div_up(kap_lo, (u128)p), d_H0) + mul_dn_W(kap_lo, sum_hi);
                u128 v_cp  = mul_dn_W(p0_cp, d_H0) + mul_dn_W(c_lo, sum_hi);
                d_H0 = loc + (v_kap < v_cp ? v_kap : v_cp);
            }
            if (pi == 0) break;

            for (int ri = 0; ri < pi; ri++) {
                int r = primes[np0 + ri], h_pr = (int)(((long long)K + (long long)p * r - 1) / ((long long)p * r));
                int lam_pr = (h_pr > 1) ? D_sig[sig][h_pr < 28 ? h_pr : 27] : 0;
                u128 Cp1_lo = div_dn((u128)(Cp_d1_min[pi] + lam_pr) * W_ONE, (u128)p) + (Cp_d2_min[pi] ? div_dn((u128)Cp_d2_min[pi] * W_ONE, (u128)p * p) : 0);
                u128 Cp1_hi = div_up((u128)(Cp_d1_max[pi] + lam_pr) * W_ONE, (u128)p) + (Cp_d2_max[pi] ? div_up((u128)Cp_d2_max[pi] * W_ONE, (u128)p * p) : 0);
                for (int ki = 0; ki < 4; ki++) {
                    int w = ki + 2, jw = sm7_idx[w]; long long h = (long long)tau0 * w;
                    u128 t1h = div_up((u128)h * W_ONE, (u128)(p - 1)), t1l = div_dn((u128)h * W_ONE, (u128)(p - 1));
                    u128 a_hi = (t1h > Cp1_lo) ? (t1h - Cp1_lo) : 0, a_lo = (t1l > Cp1_hi) ? (t1l - Cp1_hi) : 0;
                    u128 loc = 0;
                    if (a_hi < dlo) {
                        u128 pos = ((g_alpha_at_pi[pi + 1] + p1_al[pi + 1]) * (u128)h) / (u128)(p - 1), d2 = (u128)p;
                        for (int k = 2; k <= 10; k++) { d2 *= (u128)p; long long kh = (long long)k*h; int nj = smC_mul[jw][k]; u128 um = (kh<=HR?g_uhi_at_pi_m[pi+1][kh]:0)+(kh<=HSIG_U?g_umid_at_pi_m[pi+1][sig][kh]:0)+(nj>=0?p1_um[pi+1][nj]:0); if (um) pos += ((um<<WU_SH)*(u128)(p-1))/d2; }
                        u128 up = (h<=HR?g_uhi_at_pi_p[pi+1][h]:0)+(h<=HSIG_U?g_umid_at_pi_p[pi+1][sig][h]:0)+p1_up[pi+1][jw];
                        u128 neg = div_up(up << WU_SH, (u128)p), B_lo = (pos > neg) ? (pos - neg) : 0;
                        for (int qi = pi + 1; qi < n_lt; qi++) {
                            int q = primes[np0 + qi]; uint32_t dqn = d_num[np0 + qi]; u128 cq_lo = c_lo_W(dqn), dqhi = d_hi_W(dqn);
                            int h_qr = ((long long)q * r < K) ? (int)(((long long)K + (long long)q * r - 1) / ((long long)q * r)) : 0;
                            int lc = (h_qr > 1) ? D_sig[sig][h_qr < 28 ? h_qr : 27] : 0;
                            u128 C0_base = div_up((u128)(Cp_d1_max[qi] + lc) * W_ONE, (u128)q) + (Cp_d2_max[qi] ? div_up((u128)Cp_d2_max[qi] * W_ONE, (u128)q * q) : 0);
                            if ((long long)p * q < K) {
                                int h_pq = (int)(((long long)K + (long long)p * q - 1) / ((long long)p * q));
                                u128 C1_hi = (h_pq > 1) ? div_up((u128)D_sig[sig][h_pq < 28 ? h_pq : 27] * W_ONE, (u128)q) : 0;
                                size_t slot = ((size_t)sig * n_sq + pi) * n_lt + qi;
                                int off = g_wl_idx[slot].off, cnt = g_wl_idx[slot].cnt;
                                u128 acc_q = 0;
                                for (int e = 0; e < cnt; e++) {
                                    u128 b_lo = div_dn((u128)h * g_wl_buf[off + e].w * W_ONE, (u128)(q - 1));
                                    if (b_lo < C1_hi) { fprintf(stderr, "FATAL: H1 b_lo < C1_hi!\n"); exit(2); }
                                    u128 C0_hi = C0_base + div_up((u128)g_wl_buf[off + e].lam * W_ONE, (u128)q);
                                    u128 t0 = b_lo - C1_hi;
                                    u128 t1 = (2 * b_lo > C0_hi + C1_hi + dqhi) ? (2 * b_lo - C0_hi - C1_hi - dqhi) : 0;
                                    u128 d1_q = (t0 < t1) ? t0 : t1;
                                    u128 t2 = (3 * b_lo > C0_hi + C1_hi + dqhi) ? (3 * b_lo - C0_hi - C1_hi - dqhi) : 0;
                                    u128 d2_q = (b_lo < t2) ? b_lo : t2;
                                    acc_q += mul_dn_W(g_wl_buf[off + e].prob_lo, d1_q / (u128)p + d2_q / ((u128)p * p));
                                }
                                B_lo += mul_dn_W(cq_lo, acc_q);
                            } else {
                                u128 thr = C0_base + dqhi;
                                u128 d1_q = eval_wmid_diff_int(wmid_cdf[pi][qi], wmid_ew[pi][qi], (u128)h, (u128)(q - 1), thr, 2);
                                u128 d2_q = eval_wmid_diff_int(wmid_cdf[pi][qi], wmid_ew[pi][qi], (u128)h, (u128)(q - 1), thr, 3);
                                B_lo += mul_dn_W(cq_lo, d1_q / (u128)p + d2_q / ((u128)p * p));
                            }
                        }
                        loc = calc_loc_gain(dlo, c_lo, a_hi, B_lo);
                    }
                    u128 kap_lo = (a_lo < dhi) ? div_dn(W_ONE * W_ONE, W_ONE - a_lo) : c_lo;
                    if (kap_lo > c_lo) kap_lo = c_lo;
                    u128 sum_hi = 0;
                    for (int k = 2; k <= 5; k++) { int nj = smC_mul[jw][k]; if (nj >= 0 && nj < h2_lim) sum_hi += mul_dn_W(pk_base[k], d_H2[nj]); }
                    u128 v_kap = mul_dn_W(W_ONE - div_up(kap_lo, (u128)p), d_H1[ri][ki]) + mul_dn_W(kap_lo, sum_hi);
                    u128 v_cp  = mul_dn_W(p0_cp, d_H1[ri][ki]) + mul_dn_W(c_lo, sum_hi);
                    d_H1[ri][ki] = loc + (v_kap < v_cp ? v_kap : v_cp);
                }
            }
            if (pi == 1) continue;

            for (int j = 0; j < h2_lim; j++) {
                int w = sm7[j], om = sm7_omega[j]; if (om > 12) om = 12;
                long long h = (long long)tau0 * w;
                u128 Cp_hi_H2 = div_up((u128)(Cp_d1_max[pi] + g_W_bound[sig][pi][om]) * W_ONE, (u128)p) + (Cp_d2_max[pi] ? div_up((u128)Cp_d2_max[pi] * W_ONE, (u128)p * p) : 0);
                u128 t1h = div_up((u128)h * W_ONE, (u128)(p - 1)), t1l = div_dn((u128)h * W_ONE, (u128)(p - 1));
                u128 a_hi = (t1h > Cp_lo) ? (t1h - Cp_lo) : 0, a_lo = (t1l > Cp_hi_H2) ? (t1l - Cp_hi_H2) : 0;
                u128 loc = 0;
                if (a_hi < dlo) {
                    u128 pos = ((g_alpha_at_pi[pi + 1] + p1_al[pi + 1]) * (u128)h) / (u128)(p - 1), d2 = (u128)p;
                    for (int k = 2; k <= 10; k++) { d2 *= (u128)p; long long kh = (long long)k*h; int nj = smC_mul[j][k]; u128 um = (kh<=HR?g_uhi_at_pi_m[pi+1][kh]:0)+(kh<=HSIG_U?g_umid_at_pi_m[pi+1][sig][kh]:0)+(nj>=0?p1_um[pi+1][nj]:0); if (um) pos += ((um<<WU_SH)*(u128)(p-1))/d2; }
                    u128 up = (h<=HR?g_uhi_at_pi_p[pi+1][h]:0)+(h<=HSIG_U?g_umid_at_pi_p[pi+1][sig][h]:0)+p1_up[pi+1][j];
                    u128 neg = div_up(up << WU_SH, (u128)p), B_lo = (pos > neg) ? (pos - neg) : 0;
                    loc = calc_loc_gain(dlo, c_lo, a_hi, B_lo);
                }
                u128 kap_lo = (a_lo < dhi) ? div_dn(W_ONE * W_ONE, W_ONE - a_lo) : c_lo;
                if (kap_lo > c_lo) kap_lo = c_lo;
                u128 sum_hi = 0;
                for (int k = 2; k <= 5; k++) { int nj = smC_mul[j][k]; if (nj >= 0 && nj < h2_lim) sum_hi += mul_dn_W(pk_base[k], d_H2[nj]); }
                u128 v_kap = mul_dn_W(W_ONE - div_up(kap_lo, (u128)p), d_H2[j]) + mul_dn_W(kap_lo, sum_hi);
                u128 v_cp  = mul_dn_W(p0_cp, d_H2[j]) + mul_dn_W(c_lo, sum_hi);
                d_H2_nxt[j] = loc + (v_kap < v_cp ? v_kap : v_cp);
            }
            memcpy(d_H2, d_H2_nxt, h2_lim * sizeof(u128));
        }

        if (tau0 <= HSIG_D && d_glob[sig][tau0] > d_H0) d_H0 = d_glob[sig][tau0];
        R_tot += mul_dn_W(prob_lo, d_H0);
    }

    free(rgrps);
    for (int s = 0; s < 192; s++) { free(d_sig[s]); free(d_glob[s]); } free(d_sig); free(d_glob);
    for (int pi = 0; pi <= n_cut16; pi++) {
        free(g_uhi_at_pi_p[pi]); free(g_uhi_at_pi_m[pi]);
        for (int s = 0; s < 192; s++) { free(g_umid_at_pi_p[pi][s]); free(g_umid_at_pi_m[pi][s]); }
    }
    free(tmp_p); free(tmp_m); free(d_cur); free(d_nxt); free(d_sig_nxt);
    return R_tot;
}

typedef struct { int sig, tau; u128 prob_lo; } SigTauGrp;
static int cmp_st(const void *a, const void *b) {
    const SigTauGrp *x = (const SigTauGrp*)a, *y = (const SigTauGrp*)b;
    if (x->sig != y->sig) return x->sig - y->sig;
    return x->tau - y->tau;
}

static inline u128 eval_gp_term(const u128 *cdf, const u128 *ew, int p, uint32_t dn, int tau, u128 Cp_lo) {
    u128 c_lo = c_lo_W(dn), dlo = d_lo_W(dn), dhi = d_hi_W(dn);
    u128 w0_u = ((u128)dn * (u128)(p - 1)) / (D_DEN * (u128)tau);
    u128 w1_lo = ((dlo + Cp_lo) * (u128)(p - 1)) / (W_ONE * (u128)tau);
    u128 w1_hi = ((dhi + Cp_lo) * (u128)(p - 1)) / (W_ONE * (u128)tau);
    int j0 = (w0_u >= 8192) ? nsmW : sm7_le[(int)w0_u];
    int j1l = (w1_lo >= 8192) ? nsmW : sm7_le[(int)w1_lo];
    int j1h = (w1_hi >= 8192) ? nsmW : sm7_le[(int)w1_hi];
    u128 c0 = (j0 > 0) ? cdf[j0 - 1] : 0, e0 = (j0 > 0) ? ew[j0 - 1] : 0;
    u128 c1l = (j1l > 0) ? cdf[j1l - 1] : 0, e1l = (j1l > 0) ? ew[j1l - 1] : 0;
    u128 c1h = (j1h > 0) ? cdf[j1h - 1] : 0;
    u128 call = cdf[nsmW - 1];
    u128 part1 = mul_dn_W(Cp_lo, call - c1h);
    u128 p2_pos = ((e1l - e0) * (u128)tau) / (u128)(p - 1);
    u128 p2_neg = mul_up_W(dhi, c1l - c0);
    u128 part2 = (p2_pos > p2_neg) ? (p2_pos - p2_neg) : 0;
    u128 part_mid = 0;
    for (int j = j1l; j < j1h; j++) {
        u128 pw = cdf[j] - (j > 0 ? cdf[j - 1] : 0);
        if (!pw) continue;
        u128 lin = ((u128)sm7[j] * (u128)tau * W_ONE) / (u128)(p - 1);
        u128 val = (lin > dhi) ? (lin - dhi) : 0;
        if (val > Cp_lo) val = Cp_lo;
        part_mid += mul_dn_W(pw, val);
    }
    return mul_dn_W(c_lo, part1 + part2 + part_mid);
}

typedef struct { int tau, d1, d2; u128 prob_lo; } LamGrp;
static int cmp_lamgrp(const void *a, const void *b) {
    const LamGrp *x = (const LamGrp*)a, *y = (const LamGrp*)b;
    if (x->tau != y->tau) return x->tau - y->tau;
    if (x->d1 != y->d1) return x->d1 - y->d1;
    return x->d2 - y->d2;
}

static void eval_Usc_exact_int(int K, int np0, int P_mid_idx, uint64_t G_lim,
                               u128 *out_Lfin, u128 *out_Lmid, u128 *out_Ltail, u128 *out_Gp, u128 *out_lam) {
    int K_idx = np0; while (primes[K_idx] < K) K_idx++; int n_small = K_idx - np0;
    u128 **cdfW = (u128**)malloc(n_small * sizeof(u128*)), **ewW = (u128**)malloc(n_small * sizeof(u128*));
    for (int pi = 0; pi < n_small; pi++) { cdfW[pi] = (u128*)malloc(nsmW * sizeof(u128)); ewW[pi] = (u128*)malloc(nsmW * sizeof(u128)); }
    u128 pmfW_hi[2048] = {0}, nxtW_hi[2048], pmfW_lo[2048] = {0}, nxtW_lo[2048];
    u128 pmfWc[1024] = {0}, nxtWc[1024];
    pmfW_hi[0] = pmfW_lo[0] = pmfWc[0] = W_ONE;

    u128 M1_h = M1_hi, M1_l = M1_lo, M2_h = M2_hi, M3_h = M3_hi;
    u128 sum_Lfin = 0;

    for (int idx = np0; idx < P_mid_idx; idx++) {
        int p = primes[idx]; uint32_t dn = d_num[idx];
        u128 c_hi = c_hi_W(dn), c_lo = c_lo_W(dn);
        u128 a_num = (u128)dn * (u128)(p - 1);
        u128 a_hi_W = div_up(a_num * W_ONE, D_DEN);
        u128 a_lo_W = div_dn(a_num * W_ONE, D_DEN);
        u128 below_hi = 0;
        for (int j = 0; j < nsm7; j++) {
            int w = sm7[j]; if ((u128)w * D_DEN >= a_num) break;
            if (!pmfW_hi[j]) continue;
            int k = (int)(a_num / ((u128)w * D_DEN)); if (k > H0) k = H0;
            u128 term_pos = mul_up_W(a_hi_W, cdf0_hi[k]);
            u128 term_neg = (u128)w * et0_lo[k];
            if (term_pos > term_neg) below_hi += mul_up_W(pmfW_hi[j], term_pos - term_neg);
        }
        u128 sub_a = mul_dn_W(M0_lo, a_lo_W);
        u128 inner = (M1_h + below_hi > sub_a) ? (M1_h + below_hi - sub_a) : 0;
        sum_Lfin += div_up(mul_up_W(c_hi, inner), (u128)(p - 1));

        if (idx < K_idx) {
            int pi = idx - np0; u128 cp = 0, ce = 0;
            for (int j = 0; j < nsmW; j++) { cp += pmfWc[j]; ce += pmfWc[j] * (u128)sm7[j]; cdfW[pi][j] = cp; ewW[pi][j] = ce; }
        }
        u128 pd_hi[11], pd_lo[11], denom = (u128)p;
        for (int k = 2; k <= 10; k++) {
            denom *= (u128)p;
            pd_hi[k] = div_up(c_hi * (u128)(p - 1), denom);
            pd_lo[k] = div_dn(c_lo * (u128)(p - 1), denom);
        }
        u128 tail_p10 = div_up(c_hi, denom);
        pd_hi[1] = W_ONE - div_dn(c_lo, (u128)p) + tail_p10;
        pd_lo[1] = W_ONE - div_up(c_hi, (u128)p);
        memset(nxtW_hi, 0, nsm7 * sizeof(u128)); memset(nxtW_lo, 0, nsm7 * sizeof(u128));
        for (int j = 0; j < nsm7; j++) {
            if (!pmfW_hi[j]) continue;
            for (int k = 1; k <= 10; k++) {
                int nj = sm7_mul[j][k];
                if (nj >= 0) {
                    nxtW_hi[nj] += mul_up_W(pmfW_hi[j], pd_hi[k]);
                    nxtW_lo[nj] += mul_dn_W(pmfW_lo[j], pd_lo[k]);
                }
            }
        }
        memcpy(pmfW_hi, nxtW_hi, nsm7 * sizeof(u128)); memcpy(pmfW_lo, nxtW_lo, nsm7 * sizeof(u128));

        if (idx + 1 < K_idx) {
            memset(nxtWc, 0, nsmW * sizeof(u128));
            u128 p1c = W_ONE - div_up(c_hi, (u128)p), pkc[11], d2 = (u128)p;
            for (int k = 2; k <= 9; k++) { d2 *= (u128)p; pkc[k] = div_dn(c_lo * (u128)(p - 1), d2); }
            pkc[10] = div_dn(c_lo, d2);
            for (int j = 0; j < nsmW; j++) {
                if (!pmfWc[j]) continue;
                nxtWc[j] += mul_dn_W(pmfWc[j], p1c);
                for (int k = 2; k <= 10; k++) { int nj = sm7_mul[j][k]; if (nj < 0 || nj >= nsmW) nj = nsmW - 1; nxtWc[nj] += mul_dn_W(pmfWc[j], pkc[k]); }
            }
            memcpy(pmfWc, nxtWc, nsmW * sizeof(u128));
        }
        u128 pm1 = (u128)(p - 1);
        M1_h += div_up(mul_up_W(M1_h, c_hi), pm1);
        M1_l += div_dn(mul_dn_W(M1_l, c_lo), pm1);
        M2_h += div_up(mul_up_W(M2_h, c_hi) * (3*(u128)p - 1), pm1 * pm1);
        M3_h += div_up(mul_up_W(M3_h, c_hi) * (7*(u128)p*p - 2*(u128)p + 1), pm1 * pm1 * pm1);
    }

    // Exact G_p^- with (sig, tau) grouping for p > K/16 (h1 <= 16 -> D_sig is 100% EXACT!)
    fprintf(stderr, "  [U] Lfin done\n");
    int split_pi = 0; while (split_pi < n_small && primes[np0 + split_pi] <= K / 16) split_pi++;
    SigTauGrp *st = (SigTauGrp*)malloc(nslist * sizeof(SigTauGrp));
    int nst_raw = 0;
    for (int i = 0; i < nslist; i++) if (slist[i].n <= G_lim) { st[nst_raw].sig = slist[i].sig; st[nst_raw].tau = slist[i].tau; st[nst_raw].prob_lo = slist[i].prob_lo; nst_raw++; }
    qsort(st, nst_raw, sizeof(SigTauGrp), cmp_st);
    int nst = 0;
    for (int i = 0; i < nst_raw; i++) {
        if (nst > 0 && st[nst - 1].sig == st[i].sig && st[nst - 1].tau == st[i].tau) st[nst - 1].prob_lo += st[i].prob_lo;
        else st[nst++] = st[i];
    }
    u128 sum_Gp = 0;
    for (int pi = split_pi; pi < n_small; pi++) {
        int idx = np0 + pi, p = primes[idx], h1 = (K + p - 1) / p;
        uint32_t dn = d_num[idx];
        for (int g = 0; g < nst; g++) {
            int dcnt = D_sig[st[g].sig][h1];
            if (dcnt == 0) continue;
            u128 Cp_lo = div_dn((u128)dcnt * W_ONE, (u128)p);
            sum_Gp += mul_dn_W(st[g].prob_lo, eval_gp_term(cdfW[pi], ewW[pi], p, dn, st[g].tau, Cp_lo));
        }
    }
    free(st);
    for (int i = 0; i < nslist; i++) {
        if (slist[i].n > G_lim) continue;
        const int *divs = n_divs + n_div_off[i]; int nd = n_div_off[i + 1] - n_div_off[i];
        int tau = slist[i].tau; u128 prob_lo = slist[i].prob_lo; int ptr1 = 0, ptr2 = 0;
        for (int pi = split_pi - 1; pi >= 0; pi--) {
            int idx = np0 + pi, p = primes[idx], h1 = (K + p - 1) / p, h2 = (int)(((long long)K + (long long)p * p - 1) / ((long long)p * p));
            while (ptr1 < nd && divs[ptr1] < h1) ptr1++; while (ptr2 < nd && divs[ptr2] < h2) ptr2++;
            if (ptr1 == 0 && (h2 <= 1 || ptr2 == 0)) continue;
            u128 Cp_lo = div_dn((u128)ptr1 * W_ONE, (u128)p) + (h2 > 1 ? div_dn((u128)ptr2 * W_ONE, (u128)p * p) : 0);
            sum_Gp += mul_dn_W(prob_lo, eval_gp_term(cdfW[pi], ewW[pi], p, d_num[idx], tau, Cp_lo));
        }
    }

    // Exact Lambda_q^-!
    fprintf(stderr, "  [U] Gp done\n");
    u128 sum_lam = 0;
    {
        int lam_lim = K / primes[np0], n_lam_p = 0; while (np0 + n_lam_p < K_idx && primes[np0 + n_lam_p] <= lam_lim) n_lam_p++;
        int LMAX = 28;
        u128 *joint = (u128*)malloc(nsm512 * LMAX * sizeof(u128)), *nxt = (u128*)malloc(nsm512 * LMAX * sizeof(u128));
        u128 drop_l = W_ONE / 100000000000000ULL, keep_l = W_ONE / 10000000000000ULL;
        for (int pi = 1; pi < n_lam_p; pi++) {
            int idx = np0 + pi, q = primes[idx]; uint32_t dqn = d_num[idx];
            u128 cq_lo = c_lo_W(dqn), dqhi = d_hi_W(dqn);
            int h1 = (K + q - 1) / q, h2 = (int)(((long long)K + (long long)q * q - 1) / ((long long)q * q));
            int r_split = np0; while (r_split < idx && (long long)q * primes[r_split] < K) r_split++;
            u128 pmf_hi[128] = {0}, nxt_hi[128]; pmf_hi[0] = W_ONE;
            for (int r_idx = r_split; r_idx < idx; r_idx++) {
                int r = primes[r_idx]; u128 cr_hi = c_hi_W(d_num[r_idx]), cr_lo = c_lo_W(d_num[r_idx]);
                u128 p1 = W_ONE - div_up(cr_hi, (u128)r), pk[7], denom = (u128)r;
                for (int k = 2; k <= 5; k++) { denom *= (u128)r; pk[k] = div_dn(cr_lo * (u128)(r - 1), denom); }
                pk[6] = div_dn(cr_lo, denom);
                memset(nxt_hi, 0, nsm512 * sizeof(u128));
                for (int j = 0; j < nsm512; j++) { if (!pmf_hi[j]) continue; nxt_hi[j] += mul_dn_W(pmf_hi[j], p1); for (int k = 2; k <= 6; k++) nxt_hi[sm7_512_mul[j][k]] += mul_dn_W(pmf_hi[j], pk[k]); }
                memcpy(pmf_hi, nxt_hi, nsm512 * sizeof(u128));
            }
            for (int s = 0; s < 192; s++) {
                int start = g_sig_off[s], end = g_sig_off[s + 1]; if (start >= end) continue;
                memset(joint, 0, nsm512 * LMAX * sizeof(u128)); joint[0] = W_ONE; int max_lam = 0;
                for (int r_idx = np0; r_idx < r_split; r_idx++) {
                    int r = primes[r_idx]; u128 cr_hi = c_hi_W(d_num[r_idx]), cr_lo = c_lo_W(d_num[r_idx]);
                    int h_qr = (int)(((long long)K + (long long)q * r - 1) / ((long long)q * r));
                    int add_lam = (h_qr > 1) ? D_sig[s][h_qr < 28 ? h_qr : 27] : 0;
                    int new_ml = max_lam + add_lam; if (new_ml >= LMAX) new_ml = LMAX - 1;
                    u128 p1 = W_ONE - div_up(cr_hi, (u128)r), pk[7], denom = (u128)r;
                    for (int k = 2; k <= 5; k++) { denom *= (u128)r; pk[k] = div_dn(cr_lo * (u128)(r - 1), denom); }
                    pk[6] = div_dn(cr_lo, denom);
                    memset(nxt, 0, nsm512 * LMAX * sizeof(u128));
                    for (int j = 0; j < nsm512; j++) for (int l = 0; l <= max_lam; l++) {
                        u128 v = joint[j * LMAX + l]; if (v < drop_l) continue;
                        nxt[j * LMAX + l] += mul_dn_W(v, p1);
                        int nl = l + add_lam; if (nl >= LMAX) nl = LMAX - 1;
                        for (int k = 2; k <= 6; k++) nxt[sm7_512_mul[j][k] * LMAX + nl] += mul_dn_W(v, pk[k]);
                    }
                    memcpy(joint, nxt, nsm512 * LMAX * sizeof(u128)); max_lam = new_ml;
                }
                if (max_lam == 0) continue;
                memset(nxt, 0, nsm512 * LMAX * sizeof(u128));
                for (int j1 = 0; j1 < nsm512; j1++) {
                    u128 phi = pmf_hi[j1]; if (phi < drop_l) continue; int w1 = sm7[j1];
                    for (int j2 = 0; j2 < nsm512; j2++) { int prod = w1 * sm7[j2], nj = (prod >= 512) ? (nsm512 - 1) : sm7_idx[prod]; for (int l = 1; l <= max_lam; l++) { u128 v = joint[j2 * LMAX + l]; if (v > drop_l) nxt[nj * LMAX + l] += mul_dn_W(v, phi); } }
                }
                int act_w[2048], act_l[2048], nact = 0; u128 act_p[2048], act_dl[2048];
                u128 inv_qm1_lo = div_dn(W_ONE, (u128)(q - 1));
                for (int j = 0; j < nsm512; j++) for (int l = 1; l <= max_lam; l++) {
                    u128 v = nxt[j * LMAX + l];
                    if (v > keep_l) { act_w[nact] = sm7[j]; act_l[nact] = l; act_p[nact] = v; act_dl[nact] = div_dn((u128)l * W_ONE, (u128)q); nact++; }
                }
                if (nact == 0) continue;
                int cnt_s = end - start;
                LamGrp *lgrp = (LamGrp*)malloc(cnt_s * sizeof(LamGrp));
                int nlraw = 0;
                for (int pos = start; pos < end; pos++) {
                    int i = g_by_sig[pos]; if (slist[i].n > G_lim) continue;
                    const int *divs = n_divs + n_div_off[i]; int nd = n_div_off[i + 1] - n_div_off[i];
                    int lo = 0, hi = nd; while (lo < hi) { int m = (lo+hi)>>1; if (divs[m] < h1) lo = m+1; else hi = m; }
                    int d1 = lo, d2 = 0; if (h2 > 1) { lo = 0; hi = d1; while (lo < hi) { int m = (lo+hi)>>1; if (divs[m] < h2) lo = m+1; else hi = m; } d2 = lo; }
                    lgrp[nlraw].tau = slist[i].tau; lgrp[nlraw].d1 = d1; lgrp[nlraw].d2 = d2; lgrp[nlraw].prob_lo = slist[i].prob_lo;
                    nlraw++;
                }
                qsort(lgrp, nlraw, sizeof(LamGrp), cmp_lamgrp);
                int nlg = 0;
                for (int k = 0; k < nlraw; k++) {
                    if (nlg > 0 && lgrp[nlg-1].tau == lgrp[k].tau && lgrp[nlg-1].d1 == lgrp[k].d1 && lgrp[nlg-1].d2 == lgrp[k].d2) lgrp[nlg-1].prob_lo += lgrp[k].prob_lo;
                    else lgrp[nlg++] = lgrp[k];
                }
                for (int g = 0; g < nlg; g++) {
                    u128 C0_hi = div_up((u128)lgrp[g].d1 * W_ONE, (u128)q) + (lgrp[g].d2 ? div_up((u128)lgrp[g].d2 * W_ONE, (u128)q * q) : 0);
                    u128 thr = C0_hi + dqhi;
                    u128 tau_inv = (u128)lgrp[g].tau * inv_qm1_lo;
                    u128 acc = 0;
                    for (int a = 0; a < nact; a++) {
                        u128 b_lo = tau_inv * (u128)act_w[a];
                        if (b_lo <= thr) continue;
                        u128 z_excess = b_lo - thr;
                        u128 gain = (z_excess < act_dl[a]) ? z_excess : act_dl[a];
                        acc += mul_dn_W(act_p[a], mul_dn_W(cq_lo, gain));
                    }
                    sum_lam += mul_dn_W(lgrp[g].prob_lo, acc);
                }
                free(lgrp);
            }
        }
        free(joint); free(nxt);
    }

    // Exact L_mid^+ and L_tail^+!
    fprintf(stderr, "  [U] Lam done\n");
    u128 *pmfY_hi = (u128*)calloc(H0 + 1, sizeof(u128)), *pmfY_lo = (u128*)calloc(H0 + 1, sizeof(u128));
    for (int j = 0; j < nsm7; j++) {
        if (!pmfW_hi[j]) continue; int w = sm7[j], lim_t = H0 / w;
        for (int t = 1; t <= lim_t; t++) {
            if (pmf0_hi[t]) pmfY_hi[t * w] += mul_up_W(pmfW_hi[j], pmf0_hi[t]);
            if (pmf0_lo[t]) pmfY_lo[t * w] += mul_dn_W(pmfW_lo[j], pmf0_lo[t]);
        }
    }
    u128 *cdfY_hi = (u128*)malloc((H0 + 1) * sizeof(u128)), *etY_lo = (u128*)malloc((H0 + 1) * sizeof(u128));
    u128 sub_h2 = 0; cdfY_hi[0] = etY_lo[0] = 0;
    for (int t = 1; t <= H0; t++) {
        cdfY_hi[t] = cdfY_hi[t - 1] + pmfY_hi[t];
        etY_lo[t]  = etY_lo[t - 1]  + pmfY_lo[t] * (u128)t;
        u128 diff = (u128)(H0 - t);
        sub_h2 += pmfY_lo[t] * diff * diff;
    }
    u128 EH2_pos = M2_h + ((M0_hi + ((1ULL << WM2_SH) - 1)) >> WM2_SH) * (u128)H0 * (u128)H0;
    u128 EH2_neg = 2 * (u128)H0 * (M1_l >> WM2_SH) + (sub_h2 >> WM2_SH);
    u128 EH2_hi = (EH2_pos > EH2_neg) ? (EH2_pos - EH2_neg) : 0;

    u128 u0_hi[24] = {0}, u0_lo[24] = {0}, u1_hi[24] = {0}, u1_lo[24] = {0};
    u0_hi[0] = u0_lo[0] = W_ONE;
    u128 EV_hi = W_ONE, M3_cur = M3_h;
    u128 chi_hi = c_hi_W(dhi_num), chi_lo = c_lo_W(dhi_num);
    u128 sum_mid = 0;
    for (int idx = P_mid_idx; idx < nprimes; idx++) {
        int p = primes[idx]; u128 pm1 = (u128)(p - 1);
        u128 x_num = (u128)dhi_num * pm1;
        u128 sum_u_lo = 0, exp_pos = 0;
        for (int i = 0; i < 24; i++) {
            sum_u_lo += u0_lo[i] + u1_lo[i];
            if (i < 16) {
                for (int j3 = 0; j3 < 2; j3++) {
                    u128 uval = j3 ? u1_hi[i] : u0_hi[i];
                    if (uval == 0) continue;
                    u128 denom = (j3 ? 3ULL : 1ULL) * (1ULL << i) * D_DEN;
                    u128 xi_int = x_num / denom;
                    u128 H_hi;
                    if (xi_int < (u128)H0) {
                        u128 xi_hi = div_up(x_num * W_ONE, denom), xi_lo = div_dn(x_num * W_ONE, denom);
                        u128 p1 = M1_h + mul_up_W(xi_hi, cdfY_hi[xi_int]);
                        u128 n1 = mul_dn_W(M0_lo, xi_lo) + etY_lo[xi_int];
                        H_hi = (p1 > n1) ? (p1 - n1) : 0;
                    } else {
                        u128 b1 = M1_h;
                        if (x_num > (u128)H0 * denom) {
                            u128 d4 = 4 * (x_num - (u128)H0 * denom);
                            u128 num_e = EH2_hi << WM2_SH;
                            u128 q1 = num_e / d4, r1 = num_e % d4;
                            b1 = q1 * denom + div_up(r1 * denom, d4);
                        }
                        u128 d27 = 27 * xi_int * xi_int;
                        u128 q2 = (4 * M3_h) / d27, r2 = (4 * M3_h) % d27;
                        u128 b2 = (q2 << WM3_SH) + div_up(r2 << WM3_SH, d27);
                        H_hi = (b1 < b2) ? b1 : b2;
                        if (H_hi > M1_h) H_hi = M1_h;
                    }
                    exp_pos += mul_up_W(uval, H_hi);
                }
            } else {
                exp_pos += mul_up_W(u0_hi[i] + u1_hi[i], M1_h);
            }
        }
        if (EV_hi > sum_u_lo) exp_pos += mul_up_W(EV_hi - sum_u_lo, M1_h);
        sum_mid += div_up(mul_up_W(chi_hi, exp_pos), pm1);

        u128 p0h = W_ONE - div_dn(chi_lo, (u128)p), p0l = W_ONE - div_up(chi_hi, (u128)p);
        u128 p1h = div_up(2 * chi_hi * pm1, (u128)p * p), p1l = div_dn(2 * chi_lo * pm1, (u128)p * p);
        u128 p2h = div_up(3 * chi_hi * pm1, (u128)p * p * p), p2l = div_dn(3 * chi_lo * pm1, (u128)p * p * p);
        for (int i = 23; i >= 0; i--) {
            u1_hi[i] = mul_up_W(p0h, u1_hi[i]) + (i > 0 ? mul_up_W(p1h, u1_hi[i-1]) : 0) + mul_up_W(p2h, u0_hi[i]);
            u1_lo[i] = mul_dn_W(p0l, u1_lo[i]) + (i > 0 ? mul_dn_W(p1l, u1_lo[i-1]) : 0) + mul_dn_W(p2l, u0_lo[i]);
            u0_hi[i] = mul_up_W(p0h, u0_hi[i]) + (i > 0 ? mul_up_W(p1h, u0_hi[i-1]) : 0);
            u0_lo[i] = mul_dn_W(p0l, u0_lo[i]) + (i > 0 ? mul_dn_W(p1l, u0_lo[i-1]) : 0);
        }
        EV_hi += div_up(mul_up_W(EV_hi, chi_hi), pm1);
        M3_cur += div_up(mul_up_W(M3_cur, chi_hi) * (7*(u128)p*p - 2*(u128)p + 1), pm1 * pm1 * pm1);
    }
    u128 J = (u128)nprimes;
    u128 t_den = 27ULL * 225ULL * 15999ULL * J * J;
    u128 t_q = (32000ULL * M3_cur) / t_den, t_r = (32000ULL * M3_cur) % t_den;
    u128 sum_tail = (t_q << WM3_SH) + div_up(t_r << WM3_SH, t_den);

    fprintf(stderr, "  [U] M2_h=%llu (scale 2^40) EH2_hi=%llu M3_h=%llu M3_cur=%llu (scale 2^20)\n",
            (unsigned long long)(M2_h >> M2_BITS), (unsigned long long)(EH2_hi >> M2_BITS),
            (unsigned long long)(M3_h >> M3_BITS), (unsigned long long)(M3_cur >> M3_BITS));
    for (int pi = 0; pi < n_small; pi++) { free(cdfW[pi]); free(ewW[pi]); }
    free(cdfW); free(ewW); free(pmfY_hi); free(pmfY_lo); free(cdfY_hi); free(etY_lo);
    *out_Lfin = sum_Lfin; *out_Lmid = sum_mid; *out_Ltail = sum_tail; *out_Gp = sum_Gp; *out_lam = sum_lam;
}

static void print_W(u128 v) {
    u128 ip = v >> W_BITS;
    u128 fp = ((v & W_MASK) * 1000000000ULL) >> W_BITS;
    printf("%llu.%09llu", (unsigned long long)ip, (unsigned long long)fp);
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: %s <deltas_file> <K> <smooth_lim> <R_lim> [P_mid_max] [P_R_max] [fix_tail] [HD_MAX] [HSIG_D] [tau0_max]\n", argv[0]);
        return 1;
    }
    const char *dfile = argv[1];
    int K = atoi(argv[2]);
    uint64_t smooth_lim = strtoull(argv[3], NULL, 10);
    uint64_t R_lim = strtoull(argv[4], NULL, 10);
    int P_mid_max = (argc >= 6) ? atoi(argv[5]) : 120000;
    int P_R_max = (argc >= 7) ? atoi(argv[6]) : 65000;
    int fix_tail = (argc >= 8) ? atoi(argv[7]) : 1;
    int HD_MAX = (argc >= 9) ? atoi(argv[8]) : 12000;
    int HSIG_D = (argc >= 10) ? atoi(argv[9]) : 4096;
    int tau0_max = (argc >= 11) ? atoi(argv[10]) : 1000000;
    uint64_t prob_div = (argc >= 12) ? strtoull(argv[11], NULL, 10) : 0;

    struct timespec tp0, tp1, tp2, tp3, tp4, tp5;
    sieve(MAX_PRIME); init_sm7(); init_D_sig();

    FILE *fp = fopen(dfile, "r"); if (!fp) { perror("open"); return 1; }
    int np0 = 0, P_mid_idx = 0; double dhi_f = 0.44;
    char line[256];
    if (fgets(line, sizeof(line), fp)) sscanf(line, "# np0=%d P_mid_idx=%d delta_hi=%lf", &np0, &P_mid_idx, &dhi_f);
    dhi_num = (uint32_t)(dhi_f * 1000000.0 + 0.5);
    int p_val, d_val, idx = np0;
    while (fscanf(fp, "%d %d", &p_val, &d_val) == 2) {
        if (primes[idx] != p_val) { fprintf(stderr, "Prime mismatch %d vs %d\n", primes[idx], p_val); return 1; }
        d_num[idx++] = (uint32_t)d_val;
    }
    fclose(fp);
    if (fix_tail) {
        for (int i = np0; i < P_mid_idx; i++) if (primes[i] > 22453 && d_num[i] < 425800) d_num[i] = 425800;
    }
    int use_P_mid_idx = np0; while (use_P_mid_idx < P_mid_idx && primes[use_P_mid_idx] <= P_mid_max) use_P_mid_idx++;
    int P_R_idx = np0; while (P_R_idx < use_P_mid_idx && primes[P_R_idx] <= P_R_max) P_R_idx++;

    clock_gettime(CLOCK_MONOTONIC, &tp0);
    if (!compute_shearer_exact(np0, K)) { fprintf(stderr, "Shearer positivity FAILED!\n"); return 1; }
    clock_gettime(CLOCK_MONOTONIC, &tp1); fprintf(stderr, "[p] shearer %.2fs\n", ((tp1.tv_sec-tp0.tv_sec)+1e-9*(tp1.tv_nsec-tp0.tv_nsec)));
    build_tau0_exact(np0);
    clock_gettime(CLOCK_MONOTONIC, &tp2); fprintf(stderr, "[p] tau0 %.2fs\n", ((tp2.tv_sec-tp1.tv_sec)+1e-9*(tp2.tv_nsec-tp1.tv_nsec)));
    build_smooth_exact(np0, smooth_lim, K / primes[np0] + 5);
    clock_gettime(CLOCK_MONOTONIC, &tp3); fprintf(stderr, "[p] smooth %.2fs (nsm=%d)\n", ((tp3.tv_sec-tp2.tv_sec)+1e-9*(tp3.tv_nsec-tp2.tv_nsec)), nslist);

    u128 Lfin, Lmid, Ltail, Gp, Lam;
    eval_Usc_exact_int(K, np0, use_P_mid_idx, smooth_lim, &Lfin, &Lmid, &Ltail, &Gp, &Lam);
    clock_gettime(CLOCK_MONOTONIC, &tp4); fprintf(stderr, "[p] Usc %.2fs\n", ((tp4.tv_sec-tp3.tv_sec)+1e-9*(tp4.tv_nsec-tp3.tv_nsec)));
    int ngrp = 0;
    u128 R_lo = eval_R_exact_int(K, np0, P_R_idx, R_lim, HD_MAX, HSIG_D, tau0_max, prob_div, &ngrp);
    clock_gettime(CLOCK_MONOTONIC, &tp5); fprintf(stderr, "[p] R %.2fs (ngrp=%d)\n", ((tp5.tv_sec-tp4.tv_sec)+1e-9*(tp5.tv_nsec-tp4.tv_nsec)), ngrp);

    #define TDIFF(a,b) (((b).tv_sec-(a).tv_sec)+1e-9*((b).tv_nsec-(a).tv_nsec))
    u128 U_pos = I0_hi_W + Lfin + Lmid + Ltail;
    u128 U_neg = Gp + Lam + R_lo;
    u128 U_tot = (U_pos > U_neg) ? (U_pos - U_neg) : 0;

    printf("K=%d np0=%d(p0=%d) Pmid=%d PR=%d sm<=%llu R<=%llu fix=%d HD=%d HS=%d t0<=%d nsm=%d ngrp=%d [%.2fs: sh=%.2f t0=%.2f sm=%.2f U=%.2f R=%.2f]\n",
           K, np0, primes[np0], primes[use_P_mid_idx-1], primes[P_R_idx-1],
           (unsigned long long)smooth_lim, (unsigned long long)R_lim, fix_tail, HD_MAX, HSIG_D, tau0_max, nslist, ngrp,
           TDIFF(tp0,tp5), TDIFF(tp0,tp1), TDIFF(tp1,tp2), TDIFF(tp2,tp3), TDIFF(tp3,tp4), TDIFF(tp4,tp5));
    printf("  I0^+    = "); print_W(I0_hi_W); printf("  (%llu)\n", (unsigned long long)I0_hi_W);
    printf("  L_fin^+ = "); print_W(Lfin);    printf("  (%llu)\n", (unsigned long long)Lfin);
    printf("  L_mid^+ = "); print_W(Lmid);    printf("  (%llu)\n", (unsigned long long)Lmid);
    printf("  L_tail^+= "); print_W(Ltail);   printf("  (%llu)\n", (unsigned long long)Ltail);
    printf("  G_p^-   = "); print_W(Gp);      printf("  (%llu)\n", (unsigned long long)Gp);
    printf("  Lam^-   = "); print_W(Lam);     printf("  (%llu)\n", (unsigned long long)Lam);
    printf("  R_thm3^-= "); print_W(R_lo);    printf("  (%llu)\n", (unsigned long long)R_lo);
    printf("  U_tot^+ = "); print_W(U_tot);   printf("  (%llu / %llu) %s\n", (unsigned long long)U_tot, (unsigned long long)W_ONE, (U_tot < W_ONE) ? "<<< PROVED C_90 < K! >>>" : "(>=1)");
    return 0;
}
