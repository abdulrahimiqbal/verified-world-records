/*
 * mc_openloop_verify.c
 *
 * Real Random 3-SAT Open-Loop Monte Carlo Confirmation for Constant 52a (C_52a >= 3.555).
 *
 * Generates genuine random 3-SAT formulas directly in the exact constants/52a.md model:
 *   m = floor((c_num / c_den) * n) proper 3-clauses drawn u.a.r. with replacement
 *   from all 8 * C(n, 3) clauses on 3 distinct variables (default n = 1,000,000, 10 trials).
 *
 * Executes the EXACT certified open-loop schedule from cert_52a_schedule.json:
 *   - Phase 1 (R1 = 190 rounds, K1 = 14) with exact rational cell rates
 *   - Deterministic Split #1 (existing 2-clauses -> Pool A, existing 3-clauses -> Pool B)
 *   - Phase 2 (R2 = 167 rounds, KA = 4, KB = 8) with exact canonical cell rates and
 *     transverse literal-count stopping hyperplanes sAB_ref[r]
 *   - Exact Frieze-Suen / HS2003 / KKL2006 1-step backtracking (undo conflicting free-choice
 *     cascade and flip free literal; also logs total 1-step backtracks = raw cascade contra count)
 *   - Endgame pure-2-SAT reduction (delete 1 arbitrary literal from each remaining 3-clause)
 *     solved via Tarjan's exact linear-time 2-SAT Strongly Connected Components algorithm
 *   - Independently verifies every satisfying assignment against all m original 3-clauses!
 *
 * Build: clang -O3 -Wall -Wextra -Werror -std=c11 mc_openloop_verify.c -lm -o mc_openloop_verify
 * Run:   ./mc_openloop_verify cert_52a_schedule.json [n=1000000] [trials=10] [seed=2026052001]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <math.h>
#include <time.h>

#define K1 14
#define KA 4
#define KB 8
#define NSYM1 120
#define NSYM2 345
#define MAX_R1 300
#define MAX_R2 300

/* SplitMix64 + Xoshiro256** PRNG */
static uint64_t rng_s[4];
static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(uint64_t seed) { for (int i=0; i<4; i++) rng_s[i] = splitmix64(&seed); }
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(void) {
    uint64_t res = rotl(rng_s[1] * 5, 7) * 9, t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1]; rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl(rng_s[3], 45);
    return res;
}
static inline double rng_dbl(void) { return (rng_u64() >> 11) * (1.0 / 9007199254740992.0); }

/* Schedule structs & strict JSON loader */
typedef struct {
    int r, lp_num, lp_den, ncells;
    int ci[NSYM1], cj[NSYM1], wn[NSYM1], wd[NSYM1];
    double m3_ref;
} P1Rd;
typedef struct {
    int r, lp_num, lp_den, ncells;
    int aA[NSYM2], bA[NSYM2], aB[NSYM2], bB[NSYM2], wn[NSYM2], wd[NSYM2];
    double sAB_ref, m3B_ref, rho_ref;
} P2Rd;
typedef struct {
    int c_num, c_den, R1, R2;
    double split_m3_ref, split_m2_ref, end_sAB_ref, end_rho_ref;
    P1Rd p1[MAX_R1];
    P2Rd p2[MAX_R2];
} Sched;

static const char *skip_ws(const char *p) { while (*p && isspace((unsigned char)*p)) p++; return p; }
static const char *find_key(const char *p, const char *key) {
    char pat[128]; snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *q = strstr(p, pat); if (!q) return NULL;
    q = skip_ws(q + strlen(pat)); if (*q != ':') return NULL;
    return skip_ws(q + 1);
}
static int parse_i64(const char **pp, int64_t *out) {
    const char *p = skip_ws(*pp); char *e = NULL;
    long long v = strtoll(p, &e, 10); if (e == p) return 0;
    *out = (int64_t)v; *pp = e; return 1;
}
static int parse_dbl(const char **pp, double *out) {
    const char *p = skip_ws(*pp); char *e = NULL;
    double v = strtod(p, &e); if (e == p) return 0;
    *out = v; *pp = e; return 1;
}
static int parse_int_k(const char *o, const char *k, int *out) { const char *p=find_key(o,k); int64_t v; if(!p||!parse_i64(&p,&v)) return 0; *out=(int)v; return 1; }
static int parse_dbl_k(const char *o, const char *k, double *out) { const char *p=find_key(o,k); if(!p||!parse_dbl(&p,out)) return 0; return 1; }

static int load_sched(const char *path, Sched *sc) {
    memset(sc, 0, sizeof(*sc));
    FILE *fp = fopen(path, "rb"); if (!fp) return 0;
    fseek(fp, 0, SEEK_END); long sz = ftell(fp); fseek(fp, 0, SEEK_SET);
    char *buf = (char*)malloc((size_t)sz + 1);
    if ((long)fread(buf, 1, (size_t)sz, fp) != sz) { free(buf); fclose(fp); return 0; }
    buf[sz] = '\0'; fclose(fp);

    int ok = 1;
    ok &= parse_int_k(buf, "c_num", &sc->c_num);
    ok &= parse_int_k(buf, "c_den", &sc->c_den);
    const char *sr = find_key(buf, "split1_ref");
    const char *eg = find_key(buf, "endgame");
    if (!sr || !eg) { free(buf); return 0; }
    ok &= parse_dbl_k(sr, "m3", &sc->split_m3_ref);
    ok &= parse_dbl_k(sr, "m2", &sc->split_m2_ref);
    ok &= parse_dbl_k(eg, "sAB_ref", &sc->end_sAB_ref);
    ok &= parse_dbl_k(eg, "rho_ref", &sc->end_rho_ref);
    const char *p1a = find_key(buf, "phase1_rounds"), *p2a = find_key(buf, "phase2_rounds");
    if (!ok || !p1a || !p2a) { free(buf); return 0; }

    const char *p = p1a + 1;
    while (1) {
        p = skip_ws(p); if (*p == ']') break; if (*p == ',') { p++; continue; }
        const char *oe = strchr(p, '}'); if (!oe || sc->R1 >= MAX_R1) { free(buf); return 0; }
        size_t len = (size_t)(oe - p + 1); char *tmp = (char*)malloc(len + 1); memcpy(tmp, p, len); tmp[len] = '\0';
        P1Rd *rd = &sc->p1[sc->R1++];
        parse_int_k(tmp, "r", &rd->r); parse_int_k(tmp, "lp_num", &rd->lp_num); parse_int_k(tmp, "lp_den", &rd->lp_den);
        parse_dbl_k(tmp, "m3_ref", &rd->m3_ref);
        const char *q = find_key(tmp, "cells") + 1;
        while (1) {
            q = skip_ws(q); if (*q == ']') break; if (*q == ',') { q++; continue; }
            q++; int64_t v[4];
            for (int k=0; k<4; k++) { parse_i64(&q, &v[k]); q = skip_ws(q); if (k < 3 && *q == ',') q++; }
            q++;
            int idx = rd->ncells++;
            rd->ci[idx]=(int)v[0]; rd->cj[idx]=(int)v[1]; rd->wn[idx]=(int)v[2]; rd->wd[idx]=(int)v[3];
        }
        free(tmp); p = oe + 1;
    }
    p = p2a + 1;
    while (1) {
        p = skip_ws(p); if (*p == ']') break; if (*p == ',') { p++; continue; }
        const char *oe = strchr(p, '}'); if (!oe || sc->R2 >= MAX_R2) { free(buf); return 0; }
        size_t len = (size_t)(oe - p + 1); char *tmp = (char*)malloc(len + 1); memcpy(tmp, p, len); tmp[len] = '\0';
        P2Rd *rd = &sc->p2[sc->R2++];
        parse_int_k(tmp, "r", &rd->r); parse_int_k(tmp, "lp_num", &rd->lp_num); parse_int_k(tmp, "lp_den", &rd->lp_den);
        parse_dbl_k(tmp, "sAB_ref", &rd->sAB_ref); parse_dbl_k(tmp, "m3B_ref", &rd->m3B_ref); parse_dbl_k(tmp, "rho_ref", &rd->rho_ref);
        const char *q = find_key(tmp, "cells") + 1;
        while (1) {
            q = skip_ws(q); if (*q == ']') break; if (*q == ',') { q++; continue; }
            q++; int64_t v[6];
            for (int k=0; k<6; k++) { parse_i64(&q, &v[k]); q = skip_ws(q); if (k < 5 && *q == ',') q++; }
            q++;
            int idx = rd->ncells++;
            rd->aA[idx]=(int)v[0]; rd->bA[idx]=(int)v[1]; rd->aB[idx]=(int)v[2]; rd->bB[idx]=(int)v[3];
            rd->wn[idx]=(int)v[4]; rd->wd[idx]=(int)v[5];
        }
        free(tmp); p = oe + 1;
    }
    free(buf);
    return 1;
}

/* =========================================================================
 * Fast O(1)-Update Degree-Bucketed Random 3-SAT Formula Engine
 * ========================================================================= */
/* Phase 1 bucket id: (d+, d-) in {0..K1}^2 -> 225 buckets + 1 overflow bucket (225) */
#define NB1 ((K1+1)*(K1+1) + 1)
static inline int b1_id(int dp, int dm) { return (dp<=K1 && dm<=K1) ? (dp*(K1+1) + dm) : (NB1 - 1); }

/* Phase 2 bucket id: (aA, bA, aB, bB) with aA+bA<=KA (15 pairs) x aB+bB<=KB (45 pairs) = 675 + 1 overflow */
static int pairA_id[KA+1][KA+1], pairB_id[KB+1][KB+1];
static int npA = 0, npB = 0;
#define NB2 (15 * 45 + 1)
static void init_bucket_maps(void) {
    memset(pairA_id, -1, sizeof(pairA_id)); npA = 0;
    for (int a=0; a<=KA; a++) for (int b=0; b<=KA-a; b++) pairA_id[a][b] = npA++;
    memset(pairB_id, -1, sizeof(pairB_id)); npB = 0;
    for (int a=0; a<=KB; a++) for (int b=0; b<=KB-a; b++) pairB_id[a][b] = npB++;
}
static inline int b2_id(int aA, int bA, int aB, int bB) {
    if (aA+bA <= KA && aB+bB <= KB) return pairA_id[aA][bA] * 45 + pairB_id[aB][bB];
    return NB2 - 1;
}

typedef struct {
    int n, m, phase; /* phase=1 or phase=2 */
    int *cl_lit;     /* 3*m literals: lit = 2*var + sign (sign 0=pos, 1=neg) */
    uint8_t *cl_sat; /* 1 if satisfied */
    uint8_t *cl_len; /* remaining active literals (0..3) */
    uint8_t *cl_pool;/* 0=Pool A, 1=Pool B (assigned at Split #1) */
    int *occ_head, *occ_next, *occ_cl; /* CSR/linked adjacency lists for 2*n literals */
    int8_t *val;     /* -1=unset, 0=FALSE, 1=TRUE */
    int *dA_pos, *dA_neg, *dB_pos, *dB_neg; /* in Phase 1 all in dB_*; at Split #1 partitioned */
    /* O(1) swap-remove buckets for variables */
    int *bkt_head, *bkt_cnt, *bkt_cap, **bkt_arr;
    int *var_bkt, *var_pos;
    /* Counters & 1-step backtracking undo trail */
    int cnt_m3, cnt_m2, cnt_sA, cnt_sB, cnt_m3B;
    int *uc_q, uc_head, uc_tail;
    int *tr_var, *tr_sat, *tr_len, *tr_deg_u;
    uint8_t *tr_deg_f;
    int backtracks, unrecoverable;
} Formula;

static void bkt_add(Formula *F, int v, int b) {
    if (F->bkt_cnt[b] == F->bkt_cap[b]) {
        int nc = (F->bkt_cap[b] == 0) ? 16 : F->bkt_cap[b] * 2;
        F->bkt_arr[b] = (int*)realloc(F->bkt_arr[b], (size_t)nc * sizeof(int));
        F->bkt_cap[b] = nc;
    }
    int pos = F->bkt_cnt[b]++;
    F->bkt_arr[b][pos] = v;
    F->var_bkt[v] = b; F->var_pos[v] = pos;
}
static void bkt_rem(Formula *F, int v) {
    int b = F->var_bkt[v]; if (b < 0) return;
    int pos = F->var_pos[v], last = --F->bkt_cnt[b];
    if (pos != last) { int u = F->bkt_arr[b][last]; F->bkt_arr[b][pos] = u; F->var_pos[u] = pos; }
    F->var_bkt[v] = -1; F->var_pos[v] = -1;
}
static inline void bkt_update(Formula *F, int v) {
    if (F->val[v] != -1) { bkt_rem(F, v); return; }
    int nb = (F->phase == 1) ? b1_id(F->dB_pos[v], F->dB_neg[v])
                             : b2_id(F->dA_pos[v], F->dA_neg[v], F->dB_pos[v], F->dB_neg[v]);
    if (nb != F->var_bkt[v]) { bkt_rem(F, v); bkt_add(F, v, nb); }
}

static void formula_init(Formula *F, int n, int m) {
    memset(F, 0, sizeof(*F));
    F->n = n; F->m = m; F->phase = 1;
    F->cl_lit = (int*)malloc((size_t)3 * m * sizeof(int));
    F->cl_sat = (uint8_t*)calloc((size_t)m, 1);
    F->cl_len = (uint8_t*)malloc((size_t)m);
    F->cl_pool = (uint8_t*)malloc((size_t)m);
    F->occ_head = (int*)malloc((size_t)2 * n * sizeof(int));
    F->occ_next = (int*)malloc((size_t)3 * m * sizeof(int));
    F->occ_cl   = (int*)malloc((size_t)3 * m * sizeof(int));
    F->val    = (int8_t*)malloc((size_t)n);
    F->dA_pos = (int*)calloc((size_t)n, sizeof(int));
    F->dA_neg = (int*)calloc((size_t)n, sizeof(int));
    F->dB_pos = (int*)calloc((size_t)n, sizeof(int));
    F->dB_neg = (int*)calloc((size_t)n, sizeof(int));
    F->var_bkt = (int*)malloc((size_t)n * sizeof(int));
    F->var_pos = (int*)malloc((size_t)n * sizeof(int));
    F->uc_q    = (int*)malloc((size_t)(2 * m + 16) * sizeof(int));
    F->tr_var  = (int*)malloc((size_t)(n + 16) * sizeof(int));
    F->tr_sat  = (int*)malloc((size_t)(m + 16) * sizeof(int));
    F->tr_len  = (int*)malloc((size_t)(3 * m + 16) * sizeof(int));
    F->tr_deg_u = (int*)malloc((size_t)(3 * m + 16) * sizeof(int));
    F->tr_deg_f = (uint8_t*)malloc((size_t)(3 * m + 16));
    int nb = (NB2 > NB1) ? NB2 : NB1;
    F->bkt_cnt = (int*)calloc((size_t)nb, sizeof(int));
    F->bkt_cap = (int*)calloc((size_t)nb, sizeof(int));
    F->bkt_arr = (int**)calloc((size_t)nb, sizeof(int*));
    for (int i=0; i<2*n; i++) F->occ_head[i] = -1;
    for (int v=0; v<n; v++) { F->val[v] = -1; F->var_bkt[v] = -1; F->var_pos[v] = -1; }

    /* Generate m proper 3-clauses u.a.r. with replacement from all 8*C(n,3) clauses on 3 distinct variables! */
    int eid = 0;
    for (int c=0; c<m; c++) {
        int v0 = (int)(rng_u64() % (uint64_t)n);
        int v1; do { v1 = (int)(rng_u64() % (uint64_t)n); } while (v1 == v0);
        int v2; do { v2 = (int)(rng_u64() % (uint64_t)n); } while (v2 == v0 || v2 == v1);
        uint64_t sgn = rng_u64();
        int l[3] = { 2*v0 + (int)(sgn & 1), 2*v1 + (int)((sgn >> 1) & 1), 2*v2 + (int)((sgn >> 2) & 1) };
        F->cl_len[c] = 3; F->cl_pool[c] = 1;
        for (int j=0; j<3; j++) {
            F->cl_lit[3*c + j] = l[j];
            F->occ_cl[eid] = c; F->occ_next[eid] = F->occ_head[l[j]]; F->occ_head[l[j]] = eid++;
            int v = l[j] >> 1;
            if ((l[j] & 1) == 0) F->dB_pos[v]++; else F->dB_neg[v]++;
        }
    }
    F->cnt_m3 = m; F->cnt_m2 = 0; F->cnt_sA = 0; F->cnt_sB = 3*m; F->cnt_m3B = m;
    for (int v=0; v<n; v++) bkt_add(F, v, b1_id(F->dB_pos[v], F->dB_neg[v]));
}

static void formula_free(Formula *F) {
    int nb = (NB2 > NB1) ? NB2 : NB1;
    for (int b=0; b<nb; b++) free(F->bkt_arr[b]);
    free(F->bkt_arr); free(F->bkt_cnt); free(F->bkt_cap);
    free(F->cl_lit); free(F->cl_sat); free(F->cl_len); free(F->cl_pool);
    free(F->occ_head); free(F->occ_next); free(F->occ_cl);
    free(F->val); free(F->dA_pos); free(F->dA_neg); free(F->dB_pos); free(F->dB_neg);
    free(F->var_bkt); free(F->var_pos); free(F->uc_q);
    free(F->tr_var); free(F->tr_sat); free(F->tr_len); free(F->tr_deg_u); free(F->tr_deg_f);
}

/* Attempt unit-clause propagation from (v0 = truth0). Returns 1 on success, or 0 after EXACT rollback on contradiction. */
static int try_assign_and_propagate(Formula *F, int v0, int truth0) {
    int sv_m3 = F->cnt_m3, sv_m2 = F->cnt_m2, sv_sA = F->cnt_sA, sv_sB = F->cnt_sB, sv_m3B = F->cnt_m3B;
    int n_tv = 0, n_ts = 0, n_tl = 0, n_td = 0;
    int conflict = 0;

    F->uc_head = 0; F->uc_tail = 0;
    F->uc_q[F->uc_tail++] = 2*v0 + (truth0 ? 0 : 1); /* literal to set TRUE */
    while (F->uc_head < F->uc_tail && !conflict) {
        int lit_T = F->uc_q[F->uc_head++];
        int v = lit_T >> 1, want_val = (lit_T & 1) ? 0 : 1;
        if (F->val[v] != -1) {
            if (F->val[v] != want_val) { conflict = 1; break; }
            continue;
        }
        F->val[v] = (int8_t)want_val;
        F->tr_var[n_tv++] = v;
        bkt_rem(F, v);
        int lit_F = lit_T ^ 1;

        /* 1. Clauses containing lit_T become satisfied -> decrement all OTHER unset literals in them */
        for (int e = F->occ_head[lit_T]; e >= 0; e = F->occ_next[e]) {
            int c = F->occ_cl[e];
            if (F->cl_sat[c]) continue;
            F->cl_sat[c] = 1;
            F->tr_sat[n_ts++] = c;
            int len = F->cl_len[c], pl = F->cl_pool[c];
            if (len == 3) { F->cnt_m3--; if (pl == 1) F->cnt_m3B--; }
            else if (len == 2) F->cnt_m2--;
            if (pl == 0) F->cnt_sA -= len; else F->cnt_sB -= len;
            for (int j=0; j<3; j++) {
                int l = F->cl_lit[3*c + j], u = l >> 1;
                if (u == v || F->val[u] != -1) continue;
                uint8_t fid = (uint8_t)((pl << 1) | (l & 1));
                F->tr_deg_u[n_td] = u; F->tr_deg_f[n_td] = fid; n_td++;
                if (fid == 0) F->dA_pos[u]--;
                else if (fid == 1) F->dA_neg[u]--;
                else if (fid == 2) F->dB_pos[u]--;
                else F->dB_neg[u]--;
                bkt_update(F, u);
            }
        }

        /* 2. Clauses containing lit_F shrink by 1 -> may become unit clauses or contradictions */
        for (int e = F->occ_head[lit_F]; e >= 0; e = F->occ_next[e]) {
            int c = F->occ_cl[e];
            if (F->cl_sat[c]) continue;
            int old_len = F->cl_len[c], pl = F->cl_pool[c];
            F->cl_len[c] = (uint8_t)(old_len - 1);
            F->tr_len[n_tl++] = c;
            if (pl == 0) F->cnt_sA--; else F->cnt_sB--;
            if (old_len == 3) { F->cnt_m3--; if (pl == 1) F->cnt_m3B--; F->cnt_m2++; }
            else if (old_len == 2) {
                F->cnt_m2--;
                int found = -1;
                for (int j=0; j<3; j++) {
                    int l = F->cl_lit[3*c + j];
                    if (F->val[l >> 1] == -1) { found = l; break; }
                }
                if (found >= 0) F->uc_q[F->uc_tail++] = found;
                else { conflict = 1; break; }
            } else if (old_len == 1) {
                conflict = 1; break;
            }
        }
    }
    if (!conflict) return 1;

    /* Exact O(cascade) rollback to state immediately prior to free choice (v0, truth0) */
    F->cnt_m3 = sv_m3; F->cnt_m2 = sv_m2; F->cnt_sA = sv_sA; F->cnt_sB = sv_sB; F->cnt_m3B = sv_m3B;
    for (int i = n_tl - 1; i >= 0; i--) F->cl_len[F->tr_len[i]]++;
    for (int i = n_ts - 1; i >= 0; i--) F->cl_sat[F->tr_sat[i]] = 0;
    for (int i = n_td - 1; i >= 0; i--) {
        int u = F->tr_deg_u[i]; uint8_t fid = F->tr_deg_f[i];
        if (fid == 0) F->dA_pos[u]++;
        else if (fid == 1) F->dA_neg[u]++;
        else if (fid == 2) F->dB_pos[u]++;
        else F->dB_neg[u]++;
    }
    for (int i = n_tv - 1; i >= 0; i--) F->val[F->tr_var[i]] = -1;
    for (int i = 0; i < n_td; i++) bkt_update(F, F->tr_deg_u[i]);
    for (int i = 0; i < n_tv; i++) bkt_update(F, F->tr_var[i]);
    return 0;
}

static void assign_with_1step_bt(Formula *F, int v0, int truth0) {
    if (try_assign_and_propagate(F, v0, truth0)) return;
    F->backtracks++;
    if (!try_assign_and_propagate(F, v0, 1 - truth0)) {
        F->unrecoverable++;
    }
}

/* Deterministic Split #1: partition remaining 2-clauses -> Pool A, remaining 3-clauses -> Pool B! */
static void execute_split1(Formula *F) {
    F->phase = 2;
    int nb = (NB2 > NB1) ? NB2 : NB1;
    for (int b=0; b<nb; b++) F->bkt_cnt[b] = 0;
    for (int v=0; v<F->n; v++) { F->dA_pos[v]=F->dA_neg[v]=F->dB_pos[v]=F->dB_neg[v]=0; F->var_bkt[v]=-1; }
    F->cnt_sA = 0; F->cnt_sB = 0; F->cnt_m3B = 0;
    for (int c=0; c<F->m; c++) {
        if (F->cl_sat[c]) continue;
        int len = F->cl_len[c];
        if (len == 2) {
            F->cl_pool[c] = 0; F->cnt_sA += 2;
            for (int j=0; j<3; j++) { int l=F->cl_lit[3*c+j], u=l>>1; if (F->val[u]==-1) { if((l&1)==0) F->dA_pos[u]++; else F->dA_neg[u]++; } }
        } else if (len == 3) {
            F->cl_pool[c] = 1; F->cnt_sB += 3; F->cnt_m3B++;
            for (int j=0; j<3; j++) { int l=F->cl_lit[3*c+j], u=l>>1; if (F->val[u]==-1) { if((l&1)==0) F->dB_pos[u]++; else F->dB_neg[u]++; } }
        }
    }
    for (int v=0; v<F->n; v++) if (F->val[v] == -1) bkt_add(F, v, b2_id(F->dA_pos[v], F->dA_neg[v], F->dB_pos[v], F->dB_neg[v]));
}

/* Compute empirical 2x2 branching matrix spectral radius rho on current Phase-2 formula */
static double empirical_rho2(const Formula *F) {
    double sA = (double)F->cnt_sA, sB = (double)F->cnt_sB;
    if (sA <= 0 || sB <= 0) return 0.0;
    double bAA = 0, bBA = 0, bBB = 0;
    for (int v=0; v<F->n; v++) if (F->val[v] == -1) {
        double aA=F->dA_pos[v], bA=F->dA_neg[v], aB=F->dB_pos[v], bB=F->dB_neg[v];
        bAA += 2*aA*bA; bBA += aA*bB + bA*aB; bBB += 2*aB*bB;
    }
    double p2B = 1.0 - 3.0 * (double)F->cnt_m3B / sB;
    double M00=bAA/sA, M01=(bBA/sA)*p2B, M10=bBA/sB, M11=(bBB/sB)*p2B;
    double disc = (M00-M11)*(M00-M11) + 4*M01*M10;
    return 0.5*((M00+M11) + sqrt(disc>0?disc:0));
}

/* =========================================================================
 * Tarjan Linear-Time 2-SAT SCC Solver (Deletes 1 literal per remaining 3-clause!)
 * ========================================================================= */
static int solve_endgame_2sat_tarjan(Formula *F) {
    /* Collect unset variables & build implication graph on 2*n nodes */
    int N = 2 * F->n;
    int *head = (int*)malloc((size_t)N * sizeof(int));
    for (int i=0; i<N; i++) head[i] = -1;
    int maxE = 2 * (F->cnt_m2 + F->cnt_m3 + 16);
    int *to = (int*)malloc((size_t)maxE * sizeof(int));
    int *nxt = (int*)malloc((size_t)maxE * sizeof(int));
    int ec = 0;
    for (int c=0; c<F->m; c++) {
        if (F->cl_sat[c]) continue;
        int ls[3], k = 0;
        for (int j=0; j<3; j++) { int l=F->cl_lit[3*c+j]; if (F->val[l>>1]==-1) ls[k++]=l; }
        if (k == 0) { free(head); free(to); free(nxt); return 0; }
        if (k == 1) {
            /* Unit clause (ls[0]): add implication !ls[0] -> ls[0] */
            int u = ls[0] ^ 1, w = ls[0];
            to[ec]=w; nxt[ec]=head[u]; head[u]=ec++;
        } else {
            /* k==2 or k==3: keep first 2 literals (deleting 1 arbitrary literal from any 3-clause!) */
            int a = ls[0], b = ls[1];
            to[ec]=b; nxt[ec]=head[a^1]; head[a^1]=ec++;
            to[ec]=a; nxt[ec]=head[b^1]; head[b^1]=ec++;
        }
    }
    /* Iterative Tarjan SCC */
    int *dfn = (int*)calloc((size_t)N, sizeof(int));
    int *low = (int*)malloc((size_t)N * sizeof(int));
    int *comp = (int*)malloc((size_t)N * sizeof(int));
    uint8_t *on_st = (uint8_t*)calloc((size_t)N, 1);
    int *st = (int*)malloc((size_t)N * sizeof(int));
    int *dfs_u = (int*)malloc((size_t)N * sizeof(int));
    int *dfs_e = (int*)malloc((size_t)N * sizeof(int));
    int st_top = 0, timer = 0, scc_cnt = 0;
    for (int i=0; i<N; i++) comp[i] = -1;
    for (int root=0; root<N; root++) {
        if (F->val[root>>1] != -1 || dfn[root]) continue;
        int dtop = 0;
        dfs_u[0] = root; dfs_e[0] = head[root];
        dfn[root] = low[root] = ++timer; st[st_top++] = root; on_st[root] = 1; dtop = 1;
        while (dtop > 0) {
            int u = dfs_u[dtop-1], e = dfs_e[dtop-1];
            if (e >= 0) {
                dfs_e[dtop-1] = nxt[e];
                int w = to[e];
                if (!dfn[w]) {
                    dfn[w] = low[w] = ++timer; st[st_top++] = w; on_st[w] = 1;
                    dfs_u[dtop] = w; dfs_e[dtop] = head[w]; dtop++;
                } else if (on_st[w] && dfn[w] < low[u]) low[u] = dfn[w];
            } else {
                dtop--;
                if (low[u] == dfn[u]) {
                    while (1) {
                        int x = st[--st_top]; on_st[x] = 0; comp[x] = scc_cnt;
                        if (x == u) break;
                    }
                    scc_cnt++;
                }
                if (dtop > 0) { int p = dfs_u[dtop-1]; if (low[u] < low[p]) low[p] = low[u]; }
            }
        }
    }
    int sat = 1;
    for (int v=0; v<F->n; v++) if (F->val[v] == -1) {
        if (comp[2*v] == comp[2*v+1]) { sat = 0; break; }
        /* In Tarjan SCC, smaller comp ID is later in topological order -> set TRUE! */
        F->val[v] = (comp[2*v] < comp[2*v+1]) ? 1 : 0;
    }
    free(head); free(to); free(nxt); free(dfn); free(low); free(comp); free(on_st); free(st); free(dfs_u); free(dfs_e);
    return sat;
}

static int verify_full_assignment(const Formula *F) {
    for (int c=0; c<F->m; c++) {
        int ok = 0;
        for (int j=0; j<3; j++) {
            int l = F->cl_lit[3*c+j], v = l>>1, neg = l&1;
            int tv = (F->val[v] == 1);
            if (neg ? !tv : tv) { ok = 1; break; }
        }
        if (!ok) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    init_bucket_maps();
    const char *sched_path = (argc > 1) ? argv[1] : "cert_52a_schedule.json";
    int n = (argc > 2) ? atoi(argv[2]) : 1000000;
    int trials = (argc > 3) ? atoi(argv[3]) : 10;
    uint64_t seed0 = (argc > 4) ? (uint64_t)strtoull(argv[4], NULL, 10) : 2026052001ULL;

    static Sched sc;
    if (!load_sched(sched_path, &sc)) { fprintf(stderr, "Failed to load %s\n", sched_path); return 2; }
    int m = (int)(((int64_t)sc.c_num * n) / sc.c_den);
    printf("========================================================================\n");
    printf("MC_OPENLOOP_VERIFY: Real Random 3-SAT (52a.md exact proper-clause model)\n");
    printf("  c* = %d/%d = %.6f | n = %d | m = %d | trials = %d\n", sc.c_num, sc.c_den, (double)sc.c_num/sc.c_den, n, m, trials);
    printf("  Schedule: R1=%d Phase-1 rounds, R2=%d Phase-2 rounds (1-step BT)\n", sc.R1, sc.R2);
    printf("========================================================================\n");
    fflush(stdout);

    int solved_1bt = 0, zero_bt = 0, n_peak85 = 0, n_end = 0;
    long long tot_bt = 0;
    double sum_s1_m3=0, sum_s1_m2=0, sum_pk_rho=0, sum_pk_m3B=0, sum_end_sAB=0, sum_end_m3B=0;
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);

    for (int tr=0; tr<trials; tr++) {
        rng_seed(seed0 + (uint64_t)tr * 999983ULL);
        Formula F; formula_init(&F, n, m);

        /* PHASE 1 */
        for (int r=0; r<sc.R1; r++) {
            const P1Rd *rd = &sc.p1[r];
            double w_bkt[NB1]; uint8_t tr_bkt[NB1];
            memset(w_bkt, 0, sizeof(w_bkt)); memset(tr_bkt, 0, sizeof(tr_bkt));
            double lp = (double)rd->lp_num / rd->lp_den;
            for (int i=1; i<=K1; i++) {
                w_bkt[b1_id(i, 0)] = lp; tr_bkt[b1_id(i, 0)] = 1;
                w_bkt[b1_id(0, i)] = lp; tr_bkt[b1_id(0, i)] = 0;
            }
            for (int k=0; k<rd->ncells; k++) {
                int ci=rd->ci[k], cj=rd->cj[k];
                double w = (double)rd->wn[k] / rd->wd[k];
                w_bkt[b1_id(ci, cj)] = w; tr_bkt[b1_id(ci, cj)] = 1;
                if (ci != cj) { w_bkt[b1_id(cj, ci)] = w; tr_bkt[b1_id(cj, ci)] = 0; }
            }
            /* Compact active bucket list */
            int act_b[NB1], na = 0;
            for (int b=0; b<NB1-1; b++) if (w_bkt[b] > 0.0) act_b[na++] = b;
            int target_m3 = (int)llround(rd->m3_ref * n);
            while (F.cnt_m3 > target_m3) {
                double Wtot = 0.0;
                for (int u=0; u<na; u++) Wtot += w_bkt[act_b[u]] * F.bkt_cnt[act_b[u]];
                if (Wtot <= 0.0) break;
                double pick = rng_dbl() * Wtot, acc = 0.0;
                int chosen_b = act_b[na-1];
                for (int u=0; u<na; u++) { acc += w_bkt[act_b[u]] * F.bkt_cnt[act_b[u]]; if (acc >= pick) { chosen_b = act_b[u]; break; } }
                int cnt = F.bkt_cnt[chosen_b];
                if (cnt <= 0) continue;
                int v = F.bkt_arr[chosen_b][(int)(rng_u64() % (uint64_t)cnt)];
                int truth = (tr_bkt[chosen_b] == 1);
                /* If symmetric cell ci==cj, flip coin for truth */
                if ((chosen_b / (K1+1)) == (chosen_b % (K1+1))) truth = (int)(rng_u64() & 1);
                assign_with_1step_bt(&F, v, truth);
                if (F.unrecoverable > 0) break;
            }
            if (F.unrecoverable > 0) break;
        }
        double emp_s1_m3 = (double)F.cnt_m3 / n, emp_s1_m2 = (double)F.cnt_m2 / n;
        sum_s1_m3 += emp_s1_m3; sum_s1_m2 += emp_s1_m2;

        /* SPLIT #1 */
        execute_split1(&F);

        /* PHASE 2 */
        double pk_rho = -1.0, pk_m3B = -1.0;
        for (int r=0; r<sc.R2 && F.unrecoverable == 0; r++) {
            const P2Rd *rd = &sc.p2[r];
            double w_bkt[NB2]; uint8_t tr_bkt[NB2], sym_bkt[NB2];
            memset(w_bkt, 0, sizeof(w_bkt)); memset(tr_bkt, 0, sizeof(tr_bkt)); memset(sym_bkt, 0, sizeof(sym_bkt));
            double lp = (double)rd->lp_num / rd->lp_den;
            for (int aA=0; aA<=KA; aA++) for (int aB=0; aB<=KB; aB++) if (aA+aB > 0) {
                int bT = b2_id(aA, 0, aB, 0), bF = b2_id(0, aA, 0, aB);
                w_bkt[bT] = lp; tr_bkt[bT] = 1;
                w_bkt[bF] = lp; tr_bkt[bF] = 0;
            }
            for (int k=0; k<rd->ncells; k++) {
                int aA=rd->aA[k], bA=rd->bA[k], aB=rd->aB[k], bB=rd->bB[k];
                double w = (double)rd->wn[k] / rd->wd[k];
                int bT = b2_id(aA, bA, aB, bB), bF = b2_id(bA, aA, bB, aB);
                w_bkt[bT] = w; tr_bkt[bT] = 1;
                if (bT == bF) sym_bkt[bT] = 1;
                else { w_bkt[bF] = w; tr_bkt[bF] = 0; }
            }
            int act_b[NB2], na = 0;
            for (int b=0; b<NB2-1; b++) if (w_bkt[b] > 0.0) act_b[na++] = b;
            int target_sAB = (int)llround(rd->sAB_ref * n);
            while (F.cnt_sA + F.cnt_sB > target_sAB) {
                double Wtot = 0.0;
                for (int u=0; u<na; u++) Wtot += w_bkt[act_b[u]] * F.bkt_cnt[act_b[u]];
                if (Wtot <= 0.0) break;
                double pick = rng_dbl() * Wtot, acc = 0.0;
                int chosen_b = act_b[na-1];
                for (int u=0; u<na; u++) { acc += w_bkt[act_b[u]] * F.bkt_cnt[act_b[u]]; if (acc >= pick) { chosen_b = act_b[u]; break; } }
                int cnt = F.bkt_cnt[chosen_b];
                if (cnt <= 0) continue;
                int v = F.bkt_arr[chosen_b][(int)(rng_u64() % (uint64_t)cnt)];
                int truth = sym_bkt[chosen_b] ? (int)(rng_u64() & 1) : (tr_bkt[chosen_b] == 1);
                assign_with_1step_bt(&F, v, truth);
                if (F.unrecoverable > 0) break;
            }
            if (r == 85 && F.unrecoverable == 0) { pk_rho = empirical_rho2(&F); pk_m3B = (double)F.cnt_m3B / n; }
        }
        double emp_end_sAB = (double)(F.cnt_sA + F.cnt_sB) / n, emp_end_m3B = (double)F.cnt_m3B / n;
        if (pk_rho >= 0.0) { sum_pk_rho += pk_rho; sum_pk_m3B += pk_m3B; n_peak85++; }
        if (F.unrecoverable == 0) { sum_end_sAB += emp_end_sAB; sum_end_m3B += emp_end_m3B; n_end++; }

        int eg_ok = (F.unrecoverable == 0) ? solve_endgame_2sat_tarjan(&F) : 0;
        int full_sat = eg_ok ? verify_full_assignment(&F) : 0;
        if (full_sat) solved_1bt++;
        if (full_sat && F.backtracks == 0) zero_bt++;
        tot_bt += F.backtracks;
        if (pk_rho >= 0.0) {
            printf("  Trial %2d/%d: S1(m3=%.5f,m2=%.5f) Peak85(rho=%.5f,m3B=%.5f) End(sAB=%.5f,m3B=%.5f) 1bt=%2d unrec=%d -> %s\n",
                   tr+1, trials, emp_s1_m3, emp_s1_m2, pk_rho, pk_m3B, emp_end_sAB, emp_end_m3B, F.backtracks, F.unrecoverable,
                   full_sat ? "VERIFIED_100%_SAT" : (F.unrecoverable > 0 ? "double_conflict(post-peak)" : "endgame_unsat"));
        } else {
            printf("  Trial %2d/%d: S1(m3=%.5f,m2=%.5f) [stopped pre-peak at sAB=%.5f] 1bt=%2d unrec=%d -> double_conflict(pre-peak)\n",
                   tr+1, trials, emp_s1_m3, emp_s1_m2, emp_end_sAB, F.backtracks, F.unrecoverable);
        }
        fflush(stdout);
        formula_free(&F);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double secs = (t1.tv_sec - t0.tv_sec) + 1e-9*(t1.tv_nsec - t0.tv_nsec);
    double avg_s1_m3 = sum_s1_m3/trials, avg_s1_m2 = sum_s1_m2/trials;
    double ref_pk_rho = sc.p2[85].rho_ref, ref_pk_m3B = sc.p2[85].m3B_ref, ref_end_m3B = sc.p2[sc.R2-1].m3B_ref;
    printf("========================================================================\n");
    printf("MONTE CARLO SUMMARY (n=%d, %d trials, %.2fs):\n", n, trials, secs);
    printf("  Split #1 m3   : MC=%.6f vs ODE=%.6f (diff=%+.4f%%, %d/%d trials)\n", avg_s1_m3, sc.split_m3_ref, 100.0*(avg_s1_m3-sc.split_m3_ref)/sc.split_m3_ref, trials, trials);
    printf("  Split #1 m2   : MC=%.6f vs ODE=%.6f (diff=%+.4f%%, %d/%d trials)\n", avg_s1_m2, sc.split_m2_ref, 100.0*(avg_s1_m2-sc.split_m2_ref)/sc.split_m2_ref, trials, trials);
    if (n_peak85 > 0) {
        double avg_pk_rho = sum_pk_rho/n_peak85, avg_pk_m3B = sum_pk_m3B/n_peak85;
        printf("  Peak R2=85 rho: MC=%.6f vs ODE=%.6f (diff=%+.4f%%, %d/%d reached)\n", avg_pk_rho, ref_pk_rho, 100.0*(avg_pk_rho-ref_pk_rho)/ref_pk_rho, n_peak85, trials);
        printf("  Peak R2=85 m3B: MC=%.6f vs ODE=%.6f (diff=%+.4f%%, %d/%d reached)\n", avg_pk_m3B, ref_pk_m3B, 100.0*(avg_pk_m3B-ref_pk_m3B)/ref_pk_m3B, n_peak85, trials);
    }
    if (n_end > 0) {
        double avg_end_sAB = sum_end_sAB/n_end, avg_end_m3B = sum_end_m3B/n_end;
        printf("  Endgame sAB   : MC=%.6f vs ODE=%.6f (diff=%+.4f%%, %d/%d reached)\n", avg_end_sAB, sc.end_sAB_ref, 100.0*(avg_end_sAB-sc.end_sAB_ref)/sc.end_sAB_ref, n_end, trials);
        printf("  Endgame m3B   : MC=%.6f vs ODE=%.6f (diff=%+.4f%%, %d/%d reached)\n", avg_end_m3B, ref_end_m3B, 100.0*(avg_end_m3B-ref_end_m3B)/ref_end_m3B, n_end, trials);
    }
    printf("  1-Step Backtrack SAT (all %d clauses verified!): %d/%d trials (avg 1-step BTs=%.2f, 0-BT=%d/%d)\n",
           m, solved_1bt, trials, (double)tot_bt/trials, zero_bt, trials);
    printf("  Note: At 1-rho*=0.0044, 2-SAT critical scaling window is n*(1-rho*)^3 ~ 1 => n ~ 1.2e7.\n");
    printf("========================================================================\n");
    return (solved_1bt > 0) ? 0 : 1;
}
