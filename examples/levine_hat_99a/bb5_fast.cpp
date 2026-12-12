// Super-charged exact d=5 branch-and-bound engine v2 (bb5_fast.cpp) for Levine's two-player hat game.
//
// Proves: max_P H_5(P) <= max(tau_num / tau_den, max exact H_5 of surviving leaves).
// 100% EXACT INTEGER ARITHMETIC (ZERO floating-point pruning!).
//
// v2 Upgrades:
//   1. Single-register 32xuint8 AVX2 evaluators (evalM32_u8_avx2, evalM32arg_u8_avx2) whenever
//      max point count < 255 (exact fallback to uint16 AVX2 otherwise), self-tested vs scalar!
//   2. Interval-narrowing RMQ level lookup (hlo[h], hhi[h]).
//   3. Smart coupled-group subset fallback (never drops coupled bound when full A exceeds maxKc)
//      + candidate sorting by (newBlocks, unplaced, -hUB) to avoid unnecessary 2^Kc blowup!
//   4. Optional NOEVENGRP / NOPE2 / MAXKC tuning flags + rdtsc phase profiling.
//   5. Built-in path-replay soundness verification + exact-rational CHKDUMP export + LEAFOUT.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef int64_t i64;
typedef __int128 i128; typedef unsigned __int128 u128;

const int NL = 14;
const int NLAB = 62;
const i64 UNIT_H = (i64)1 << 25; // U = 1 / (2^25 * 105), 1/13440 = 2^18 U = 262144 U

u64 C[NL + 1], PMoff[NL + 1];
vector<u32> childStart[NL];
vector<uint8_t> kval[NL];
u32* Ntab; u32* PMall;
inline u32 PMat(int j, u32 idx) { return j == NL ? Ntab[idx] : PMall[PMoff[j] + idx]; }
static inline int par(int v) { return __builtin_popcount(v) & 1; }

void buildLevels() {
    kval[0] = {0}; C[0] = 1;
    for (int j = 0; j < NL; j++) {
        childStart[j].resize(C[j]); u64 s = 0;
        for (u64 i = 0; i < C[j]; i++) { childStart[j][i] = (u32)s; s += kval[j][i] + 1; }
        C[j + 1] = s;
        if (j + 1 < NL) {
            kval[j + 1].resize(s); u64 p = 0;
            for (u64 i = 0; i < C[j]; i++) {
                int k = kval[j][i];
                for (int c = 0; c <= k; c++) kval[j + 1][p++] = (c < k ? k : k + 1);
            }
        }
    }
    PMoff[0] = 0; for (int j = 0; j < NL; j++) PMoff[j + 1] = PMoff[j] + C[j];
}

// ---------- AVX2 evaluators (u16 and fast single-register 32xuint8) ----------
static inline u32 hmin128(__m128i w) { return (u32)_mm_cvtsi128_si32(_mm_minpos_epu16(w)) & 0xFFFF; }
static inline u32 hmin256(__m256i w) {
    return hmin128(_mm_min_epu16(_mm256_castsi256_si128(w), _mm256_extracti128_si256(w, 1)));
}
static inline u32 hmax256_u8(__m256i v) {
    __m128i m16 = _mm_max_epu8(_mm256_castsi256_si128(v), _mm256_extracti128_si256(v, 1));
    __m128i m8  = _mm_max_epu8(m16, _mm_srli_si128(m16, 8));
    __m128i m4  = _mm_max_epu8(m8,  _mm_srli_si128(m8,  4));
    __m128i m2  = _mm_max_epu8(m4,  _mm_srli_si128(m4,  2));
    u32 r = (u32)_mm_cvtsi128_si32(m2);
    u32 a = r & 0xFFu, b = (r >> 8) & 0xFFu;
    return a > b ? a : b;
}

u64 evalM16_avx2(int K, const uint16_t (*vec)[16]) {
    int r = K < 4 ? K : 4, outer = K - r, nin = 1 << r;
    __m256i T[16], P[32];
    T[0] = _mm256_setzero_si256();
    for (int t = 1; t < nin; t++)
        T[t] = _mm256_add_epi16(T[t & (t - 1)], _mm256_loadu_si256((const __m256i*)vec[outer + __builtin_ctz(t)]));
    for (int b = 0; b < outer; b++) P[b] = _mm256_loadu_si256((const __m256i*)vec[b]);
    const u32 BASE = 10000;
    __m256i w = _mm256_set1_epi16(BASE);
    u64 acc = 0;
    auto inner = [&]() -> u32 {
        u32 s = 0;
        for (int t = 0; t < nin; t++) s += hmin256(_mm256_sub_epi16(w, T[t]));
        return s;
    };
    acc += inner();
    u64 lim = 1ull << outer;
    for (u64 s = 1; s < lim; s++) {
        int b = __builtin_ctzll(s); u64 g = s ^ (s >> 1);
        if ((g >> b) & 1) w = _mm256_sub_epi16(w, P[b]);
        else w = _mm256_add_epi16(w, P[b]);
        acc += inner();
    }
    return (u64)BASE * (1ull << K) - acc;
}

// Fast single-register 32xuint8 evaluator (requires sum of all K rows at every x <= 255!)
u64 evalM32_u8_avx2(int K, const uint8_t (*vec)[32]) {
    int r = K < 4 ? K : 4, outer = K - r, nin = 1 << r;
    __m256i T[16], P[64];
    T[0] = _mm256_setzero_si256();
    for (int t = 1; t < nin; t++)
        T[t] = _mm256_add_epi8(T[t & (t - 1)], _mm256_loadu_si256((const __m256i*)vec[outer + __builtin_ctz(t)]));
    for (int b = 0; b < outer; b++) P[b] = _mm256_loadu_si256((const __m256i*)vec[b]);
    __m256i w = _mm256_setzero_si256();
    u64 tot = 0;
    auto inner = [&]() -> u32 {
        u32 s = 0;
        for (int t = 0; t < nin; t++) s += hmax256_u8(_mm256_add_epi8(w, T[t]));
        return s;
    };
    tot += inner();
    u64 lim = 1ull << outer;
    for (u64 s = 1; s < lim; s++) {
        int b = __builtin_ctzll(s); u64 g = s ^ (s >> 1);
        if ((g >> b) & 1) w = _mm256_add_epi8(w, P[b]);
        else w = _mm256_sub_epi8(w, P[b]);
        tot += inner();
    }
    return tot;
}

u64 evalM32arg_u8_avx2(int K, const uint8_t (*vec)[32], uint8_t* arg) {
    int r = K < 4 ? K : 4, outer = K - r, nin = 1 << r;
    __m256i T[16], P[64];
    T[0] = _mm256_setzero_si256();
    for (int t = 1; t < nin; t++)
        T[t] = _mm256_add_epi8(T[t & (t - 1)], _mm256_loadu_si256((const __m256i*)vec[outer + __builtin_ctz(t)]));
    for (int b = 0; b < outer; b++) P[b] = _mm256_loadu_si256((const __m256i*)vec[b]);
    __m256i w = _mm256_setzero_si256();
    u64 tot = 0;
    auto inner = [&](u64 G) {
        u32 s = 0; uint8_t* out = arg + (G << r);
        for (int t = 0; t < nin; t++) {
            __m256i v = _mm256_add_epi8(w, T[t]);
            u32 mx = hmax256_u8(v);
            s += mx;
            u32 mask = (u32)_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, _mm256_set1_epi8((char)mx)));
            out[t] = (uint8_t)__builtin_ctz(mask);
        }
        tot += s;
    };
    inner(0);
    u64 lim = 1ull << outer;
    for (u64 s = 1; s < lim; s++) {
        int b = __builtin_ctzll(s); u64 g = s ^ (s >> 1);
        if ((g >> b) & 1) w = _mm256_add_epi8(w, P[b]);
        else w = _mm256_sub_epi8(w, P[b]);
        inner(g);
    }
    return tot;
}

u64 evalM32_avx2(int K, const uint16_t (*vec)[32]) {
    int r = K < 4 ? K : 4, outer = K - r, nin = 1 << r;
    __m256i T0[16], T1[16], P0[64], P1[64];
    T0[0] = T1[0] = _mm256_setzero_si256();
    for (int t = 1; t < nin; t++) {
        int i = __builtin_ctz(t), u = t & (t - 1);
        T0[t] = _mm256_add_epi16(T0[u], _mm256_loadu_si256((const __m256i*)vec[outer + i]));
        T1[t] = _mm256_add_epi16(T1[u], _mm256_loadu_si256((const __m256i*)(vec[outer + i] + 16)));
    }
    for (int b = 0; b < outer; b++) {
        P0[b] = _mm256_loadu_si256((const __m256i*)vec[b]);
        P1[b] = _mm256_loadu_si256((const __m256i*)(vec[b] + 16));
    }
    const u32 BASE = 10000;
    __m256i w0 = _mm256_set1_epi16(BASE), w1 = w0;
    u64 acc = 0;
    auto inner = [&]() -> u32 {
        u32 s = 0;
        for (int t = 0; t < nin; t++) {
            __m256i v0 = _mm256_sub_epi16(w0, T0[t]);
            __m256i v1 = _mm256_sub_epi16(w1, T1[t]);
            s += hmin256(_mm256_min_epu16(v0, v1));
        }
        return s;
    };
    acc += inner();
    u64 lim = 1ull << outer;
    for (u64 s = 1; s < lim; s++) {
        int b = __builtin_ctzll(s); u64 g = s ^ (s >> 1);
        if ((g >> b) & 1) { w0 = _mm256_sub_epi16(w0, P0[b]); w1 = _mm256_sub_epi16(w1, P1[b]); }
        else { w0 = _mm256_add_epi16(w0, P0[b]); w1 = _mm256_add_epi16(w1, P1[b]); }
        acc += inner();
    }
    return (u64)BASE * (1ull << K) - acc;
}

u64 evalM32arg_avx2(int K, const uint16_t (*vec)[32], uint8_t* arg) {
    int r = K < 4 ? K : 4, outer = K - r, nin = 1 << r;
    __m256i T0[16], T1[16], P0[64], P1[64];
    T0[0] = T1[0] = _mm256_setzero_si256();
    for (int t = 1; t < nin; t++) {
        int i = __builtin_ctz(t), u = t & (t - 1);
        T0[t] = _mm256_add_epi16(T0[u], _mm256_loadu_si256((const __m256i*)vec[outer + i]));
        T1[t] = _mm256_add_epi16(T1[u], _mm256_loadu_si256((const __m256i*)(vec[outer + i] + 16)));
    }
    for (int b = 0; b < outer; b++) {
        P0[b] = _mm256_loadu_si256((const __m256i*)vec[b]);
        P1[b] = _mm256_loadu_si256((const __m256i*)(vec[b] + 16));
    }
    const u32 BASE = 10000;
    __m256i w0 = _mm256_set1_epi16(BASE), w1 = w0;
    u64 acc = 0;
    auto inner = [&](u64 G) {
        u32 s = 0; uint8_t* out = arg + (G << r);
        for (int t = 0; t < nin; t++) {
            __m256i v0 = _mm256_sub_epi16(w0, T0[t]);
            __m256i v1 = _mm256_sub_epi16(w1, T1[t]);
            u32 m = hmin256(_mm256_min_epu16(v0, v1));
            s += m;
            __m256i vm = _mm256_set1_epi16((short)m);
            u32 mlo = (u32)_mm256_movemask_epi8(_mm256_cmpeq_epi16(v0, vm));
            if (mlo) out[t] = (uint8_t)(__builtin_ctz(mlo) >> 1);
            else {
                u32 mhi = (u32)_mm256_movemask_epi8(_mm256_cmpeq_epi16(v1, vm));
                out[t] = (uint8_t)(16 + (__builtin_ctz(mhi) >> 1));
            }
        }
        acc += s;
    };
    inner(0);
    u64 lim = 1ull << outer;
    for (u64 s = 1; s < lim; s++) {
        int b = __builtin_ctzll(s); u64 g = s ^ (s >> 1);
        if ((g >> b) & 1) { w0 = _mm256_sub_epi16(w0, P0[b]); w1 = _mm256_sub_epi16(w1, P1[b]); }
        else { w0 = _mm256_add_epi16(w0, P0[b]); w1 = _mm256_add_epi16(w1, P1[b]); }
        inner(g);
    }
    return (u64)BASE * (1ull << K) - acc;
}

void buildN32(int K, const uint8_t* arg, u32 (*N)[32]) {
    memset(N, 0, sizeof(u32) * 32 * (K + 1));
    int r = K < 4 ? K : 4, outer = K - r; int blk[32];
    for (int p = 0; p < K; p++) blk[p] = p < r ? outer + p : p - r;
    for (u64 idx = 0; idx < (1ull << K); idx++) {
        int x = arg[idx]; N[K][x]++;
        for (u64 m = idx; m; m &= m - 1) N[blk[__builtin_ctzll(m)]][x]++;
    }
}

const int PB_MAXK = 14;
u64 pairEval16(int K, const uint16_t (*vec)[16], u64* b0, u64* b1) {
    int r = K < 4 ? K : 4, outer = K - r, nin = 1 << r;
    __m128i T[16][2], P[64][2];
    T[0][0] = T[0][1] = _mm_setzero_si128();
    for (int t = 1; t < nin; t++) {
        int i = __builtin_ctz(t), u = t & (t - 1);
        T[t][0] = _mm_add_epi16(T[u][0], _mm_loadu_si128((const __m128i*)vec[outer + i]));
        T[t][1] = _mm_add_epi16(T[u][1], _mm_loadu_si128((const __m128i*)(vec[outer + i] + 8)));
    }
    for (int b = 0; b < outer; b++) {
        P[b][0] = _mm_loadu_si128((const __m128i*)vec[b]);
        P[b][1] = _mm_loadu_si128((const __m128i*)(vec[b] + 8));
    }
    const u32 BASE = 10000;
    __m128i w0 = _mm_set1_epi16(BASE), w1 = w0;
    size_t nw = K <= 6 ? 1 : (size_t)1 << (K - 6);
    memset(b0, 0, nw * 8); memset(b1, 0, nw * 8);
    uint16_t* q0 = (uint16_t*)b0; uint16_t* q1 = (uint16_t*)b1;
    u64 acc = 0;
    auto inner = [&](u64 G) {
        u32 s = 0, m0 = 0, m1 = 0;
        for (int t = 0; t < nin; t++) {
            u32 a = hmin128(_mm_sub_epi16(w0, T[t][0])), b = hmin128(_mm_sub_epi16(w1, T[t][1]));
            s += a < b ? a : b;
            m0 |= (u32)(a <= b) << t; m1 |= (u32)(b <= a) << t;
        }
        acc += s;
        if (r == 4) { q0[G] = (uint16_t)m0; q1[G] = (uint16_t)m1; }
        else { b0[0] = m0; b1[0] = m1; }
    };
    inner(0);
    u64 lim = 1ull << outer;
    for (u64 s = 1; s < lim; s++) {
        int b = __builtin_ctzll(s); u64 g = s ^ (s >> 1);
        if ((g >> b) & 1) { w0 = _mm_sub_epi16(w0, P[b][0]); w1 = _mm_sub_epi16(w1, P[b][1]); }
        else { w0 = _mm_add_epi16(w0, P[b][0]); w1 = _mm_add_epi16(w1, P[b][1]); }
        inner(g);
    }
    return (u64)BASE * (1ull << K) - acc;
}
static const u64 PB_MSK[6] = {
    0xAAAAAAAAAAAAAAAAull, 0xCCCCCCCCCCCCCCCCull, 0xF0F0F0F0F0F0F0F0ull,
    0xFF00FF00FF00FF00ull, 0xFFFF0000FFFF0000ull, 0xFFFFFFFF00000000ull
};
static inline int pbBit(int K, int j) { int r = K < 4 ? K : 4, outer = K - r; return j < outer ? r + j : j - outer; }
void pbCount(int K, const u64* bits, const u64* bits2, u32* D) {
    size_t nw = K <= 6 ? 1 : (size_t)1 << (K - 6);
    u64 tot = 0; u64 lowc[6] = {0, 0, 0, 0, 0, 0}; u32 hic[16]; memset(hic, 0, sizeof hic);
    for (size_t w = 0; w < nw; w++) {
        u64 v = bits2 ? (bits[w] & bits2[w]) : bits[w];
        u32 pc = __builtin_popcountll(v); tot += pc;
        for (int p = 0; p < 6; p++) lowc[p] += __builtin_popcountll(v & PB_MSK[p]);
        for (size_t m = w; m; m &= m - 1) hic[__builtin_ctzll(m)] += pc;
    }
    D[K] = (u32)tot;
    for (int j = 0; j < K; j++) { int p = pbBit(K, j); D[j] = p < 6 ? (u32)lowc[p] : hic[p - 6]; }
}
u32 pbCount2(int K, const u64* bits, const u64* bits2, int j1, int j2) {
    size_t nw = K <= 6 ? 1 : (size_t)1 << (K - 6);
    int p1 = pbBit(K, j1), p2 = pbBit(K, j2);
    u64 c = 0, lowm = ~0ull; size_t him = 0;
    if (p1 < 6) lowm &= PB_MSK[p1]; else him |= (size_t)1 << (p1 - 6);
    if (p2 < 6) lowm &= PB_MSK[p2]; else him |= (size_t)1 << (p2 - 6);
    for (size_t w = 0; w < nw; w++) if ((w & him) == him) c += __builtin_popcountll(bits[w] & bits2[w] & lowm);
    return (u32)c;
}

// ---------- d=5 geometry ----------
uint16_t GV5[NLAB][32];
uint8_t GV5_u8[NLAB][32];
alignas(32) u32 cov5Mask[NLAB][32];
struct NRF { int8_t cpos[NLAB]; int shared[6]; int hyp[3]; int nh = 0; };
vector<NRF> nrf;
vector<array<int, 3>> rootFrameBasis;
vector<int> FofL[NLAB], HofL[NLAB];
int hypNormal[30], hypRF[30], hypNR[30][14], hypLab[30][30];
uint16_t HV[30][30][16];
uint16_t HVP[30][8][30][16];
int rootLab[30]; uint16_t RV[30][16];
u32 hypOfLab[NLAB];
int g4[30][14];
int dpos[30][NLAB];
u128 maskFrom[31];

vector<i64> capVal; int nlev = 0;
vector<u128> allKeys;
vector<uint8_t> keyLev;
vector<uint8_t> blkMin;
vector<vector<uint8_t>> sparse;
const int BS = 64;

inline int rmq(size_t a, size_t b) {
    int m = 255;
    size_t ba = (a + BS - 1) / BS, bb = b / BS;
    if (ba >= bb) { for (size_t i = a; i < b; i++) m = min<int>(m, keyLev[i]); return m; }
    for (size_t i = a; i < ba * BS; i++) m = min<int>(m, keyLev[i]);
    for (size_t i = bb * BS; i < b; i++) m = min<int>(m, keyLev[i]);
    size_t len = bb - ba; int k = 63 - __builtin_clzll(len);
    m = min<int>(m, min(sparse[k][ba], sparse[k][bb - (1ull << k)]));
    return m;
}
inline int narrowLevel(u128 key, int len, size_t& lo, size_t& hi) {
    u128 hival = key | maskFrom[len];
    const u128* base = allKeys.data();
    size_t a, b;
    if (hi - lo <= 24) {
        a = lo; while (a < hi && base[a] < key) a++;
        b = a; while (b < hi && base[b] <= hival) b++;
    } else {
        a = lower_bound(base + lo, base + hi, key) - base;
        b = upper_bound(base + a, base + hi, hival) - base;
    }
    lo = a; hi = b;
    if (a >= b) return nlev;
    return rmq(a, b);
}

void buildGeometry() {
    for (int i = 0; i < NLAB; i++) {
        int a = i / 2 + 1, b = i % 2;
        for (int x = 0; x < 32; x++) {
            GV5[i][x] = par(a & x) ^ b;
            GV5_u8[i][x] = (uint8_t)GV5[i][x];
            cov5Mask[i][x] = GV5[i][x] ? 0xFFFFFFFFu : 0u;
        }
    }
    set<array<int, 7>> subs;
    for (int u = 1; u < 32; u++) for (int v = u + 1; v < 32; v++) for (int w = v + 1; w < 32; w++) {
        if ((u ^ v) == w) continue;
        array<int, 7> s = {u, v, w, u ^ v, u ^ w, v ^ w, u ^ v ^ w}; sort(s.begin(), s.end());
        if (s[0] == 0) continue;
        subs.insert(s);
    }
    assert(subs.size() == 155);
    vector<array<int, 7>> nrList;
    for (auto& s : subs) {
        bool inRoot = true; for (int a : s) if (a & 16) inRoot = false;
        if (inRoot) {
            int u = s[0], v = s[1], w = -1;
            for (int a : s) if (a != u && a != v && a != (u ^ v)) { w = a; break; }
            rootFrameBasis.push_back({u, v, w});
        } else nrList.push_back(s);
    }
    assert(rootFrameBasis.size() == 15 && nrList.size() == 140);
    for (auto& s : nrList) {
        NRF F; memset(F.cpos, -1, sizeof F.cpos);
        vector<int> out; for (int a : s) if (a & 16) out.push_back(a);
        sort(out.begin(), out.end()); assert(out.size() == 4 && (out[0] ^ out[1] ^ out[2]) == out[3]);
        int w3 = out[0], w1 = out[0] ^ out[1], w2 = out[0] ^ out[2];
        for (int a : s) {
            int phi = -1;
            for (int c = 0; c < 8; c++)
                if ((((c & 1) ? w1 : 0) ^ ((c & 2) ? w2 : 0) ^ ((c & 4) ? w3 : 0)) == a) phi = c;
            assert(phi > 0);
            for (int b = 0; b < 2; b++) {
                int i = 2 * (a - 1) + b; F.cpos[i] = 2 * (phi - 1) + b;
                for (int x = 0; x < 32; x++) {
                    int px = par(w1 & x) | (par(w2 & x) << 1) | (par(w3 & x) << 2);
                    assert(GV5[i][x] == (par(phi & px) ^ b));
                }
            }
        }
        int expect = 6;
        for (int i = 0; i < NLAB; i++) if (F.cpos[i] >= 0) {
            if (i < 30) { assert(F.cpos[i] < 6); F.shared[F.cpos[i]] = i; }
            else { assert(F.cpos[i] == expect); expect++; }
        }
        assert(expect == 14);
        nrf.push_back(F);
    }
    for (int f = 0; f < 140; f++) for (int i = 30; i < NLAB; i++) if (nrf[f].cpos[i] >= 0) FofL[i].push_back(f);
    int h = 0;
    for (int n = 1; n < 32; n++) {
        if (n == 16) continue;
        hypNormal[h] = n;
        int jb = __builtin_ctz(n); int npt = 0; int pts[16];
        for (int x = 0; x < 32; x++) if (!(x >> jb & 1)) pts[npt++] = x;
        int nl = 0;
        for (int i = 0; i < NLAB; i++) {
            int a = i / 2 + 1;
            if (!par(a & n)) {
                hypLab[h][nl] = i;
                for (int p = 0; p < 16; p++) HV[h][nl][p] = GV5[i][pts[p]];
                nl++;
            }
        }
        assert(nl == 30);
        for (int i = 30; i < NLAB; i++) { int a = i / 2 + 1; if (!par(a & n)) HofL[i].push_back(h); }
        int nnr = 0;
        for (int f = 0; f < 140; f++) {
            bool in = true;
            for (int i = 0; i < NLAB; i++) if (nrf[f].cpos[i] >= 0 && par((i / 2 + 1) & n)) in = false;
            if (in) { hypNR[h][nnr++] = f; nrf[f].hyp[nrf[f].nh++] = h; }
        }
        assert(nnr == 14);
        hypRF[h] = -1;
        for (int r = 0; r < 15; r++) {
            auto& B = rootFrameBasis[r];
            if (!par(B[0] & n) && !par(B[1] & n) && !par(B[2] & n)) { assert(hypRF[h] < 0); hypRF[h] = r; }
        }
        assert(hypRF[h] >= 0);
        h++;
    }
    for (int f = 0; f < 140; f++) assert(nrf[f].nh == 3);
    for (int h = 0; h < 30; h++) {
        int n = hypNormal[h];
        vector<int> out; for (int a = 16; a < 32; a++) if (!par(a & n)) out.push_back(a);
        sort(out.begin(), out.end()); assert(out.size() == 8);
        int d2 = out[0] ^ out[1], d3 = out[0] ^ out[2], d5 = out[0] ^ out[4];
        for (int r = 0; r < 8; r++) assert(out[r] == (out[0] ^ ((r & 1) ? d2 : 0) ^ ((r & 2) ? d3 : 0) ^ ((r & 4) ? d5 : 0)));
        for (int i = 0; i < NLAB; i++) dpos[h][i] = -1;
        for (int a = 1; a < 32; a++) {
            if (par(a & n)) continue;
            int base = a & 16 ? a ^ out[0] : a, phi = -1;
            for (int c = 0; c < 8; c++)
                if ((((c & 1) ? d2 : 0) ^ ((c & 2) ? d3 : 0) ^ ((c & 4) ? d5 : 0)) == base) phi = c;
            assert(phi >= 0); if (a & 16) phi += 8; assert(phi > 0);
            for (int b = 0; b < 2; b++) { int i = 2 * (a - 1) + b, p = 2 * (phi - 1) + b; dpos[h][i] = p; if (p < 14) g4[h][p] = i; }
        }
        int expect = 14;
        for (int i = 30; i < NLAB; i++) if (dpos[h][i] >= 0) { assert(dpos[h][i] == expect); expect++; }
        assert(expect == 30);
    }
    for (int h = 0; h < 30; h++) {
        for (int i = 30; i < NLAB; i += 2) {
            if (dpos[h][i] < 0) continue;
            int q = (dpos[h][i] - 14) / 2;
            int ti = -1; for (int t = 0; t < 30; t++) if (hypLab[h][t] == i) ti = t;
            assert(ti >= 0 && hypLab[h][ti + 1] == i + 1);
            int perm[16], n1 = 0, n0 = 8;
            for (int p = 0; p < 16; p++) { if (HV[h][ti][p]) perm[n1++] = p; else perm[n0++] = p; assert(HV[h][ti + 1][p] == 1 - HV[h][ti][p]); }
            assert(n1 == 8 && n0 == 16);
            for (int t = 0; t < 30; t++) for (int p = 0; p < 16; p++) HVP[h][q][t][p] = HV[h][t][perm[p]];
        }
    }
    for (int p = 0; p <= 30; p++) { u128 m = 0xFF; for (int q = p; q < 30; q++) m |= (u128)15 << (4 * (29 - q) + 8); maskFrom[p] = m; }
    for (int i = 30; i < NLAB; i++) assert(FofL[i].size() == 35 && HofL[i].size() == 15);
    for (int i = 0; i < NLAB; i++) { hypOfLab[i] = 0; for (int h = 0; h < 30; h++) if (dpos[h][i] >= 0) hypOfLab[i] |= 1u << h; }
    for (int i = 0; i < 30; i++) { rootLab[i] = i; for (int x = 0; x < 16; x++) RV[i][x] = GV5[i][x]; }
}

u32 frameNbasis(const int* asg, const array<int, 3>& B) {
    int arr[14];
    for (int c = 1; c < 8; c++) {
        int a = ((c & 1) ? B[0] : 0) ^ ((c & 2) ? B[1] : 0) ^ ((c & 4) ? B[2] : 0);
        for (int b = 0; b < 2; b++) arr[2 * (c - 1) + b] = asg[2 * (a - 1) + b];
    }
    int mp[64]; memset(mp, -1, sizeof mp); int k = 0; u32 idx = 0;
    for (int p = 0; p < 14; p++) { if (mp[arr[p]] < 0) mp[arr[p]] = k++; idx = childStart[p][idx] + mp[arr[p]]; }
    return Ntab[idx];
}

i64 exactH4U(const int* asg, const int* labs, const uint16_t (*cv)[16]) {
    int mp[64]; memset(mp, -1, sizeof mp); int K = 0;
    uint16_t vec[30][16]; memset(vec, 0, sizeof vec);
    for (int t = 0; t < 30; t++) {
        int g = asg[labs[t]];
        if (mp[g] < 0) mp[g] = K++;
        for (int x = 0; x < 16; x++) vec[mp[g]][x] += cv[t][x];
    }
    if (K > 24) return -1;
    u64 M = evalM16_avx2(K, vec);
    return (i64)M * 7 * ((i64)1 << (24 - K));
}

// ---------- Target & global data ----------
i64 tauNum = 4760, tauDen = 13440;
i64 thr31 = 0;
vector<i64> gstar; i64 gsz = 0;
int DSYM = 12;

struct Root {
    i64 hU;
    vector<int> rgs;
    vector<array<uint8_t, 32>> hinv;
    vector<array<uint8_t, 32>> sigma;
};
vector<Root> roots;

void buildRootSym(Root& R) {
    int K0 = *max_element(R.rgs.begin(), R.rgs.end()) + 1;
    for (int u1 = 1; u1 < 16; u1++)
    for (int u2 = 1; u2 < 16; u2++) if (u2 != u1)
    for (int u3 = 1; u3 < 16; u3++) {
        int s12 = u1 ^ u2;
        if (u3 == u1 || u3 == u2 || u3 == s12) continue;
        int span3 = 1 | (1 << u1) | (1 << u2) | (1 << s12) |
                    (1 << u3) | (1 << (u3 ^ u1)) | (1 << (u3 ^ u2)) | (1 << (u3 ^ s12));
        for (int u4 = 1; u4 < 16; u4++) {
            if ((span3 >> u4) & 1) continue;
            int us[4] = {u1, u2, u3, u4};
            int Ma[16]; Ma[0] = 0;
            for (int a = 1; a < 16; a++) Ma[a] = Ma[a & (a - 1)] ^ us[__builtin_ctz(a)];
            for (int c = 0; c < 16; c++)
            for (int sw = 0; sw < 2; sw++) {
                int p[30];
                for (int i = 0; i < 30; i++) { int a = i / 2 + 1, b = i % 2; p[i] = 2 * (Ma[a] - 1) + (b ^ par(a & c) ^ sw); }
                int sig[32]; memset(sig, -1, sizeof sig); bool st = true;
                for (int i = 0; i < 30 && st; i++) {
                    int a = R.rgs[i], b = R.rgs[p[i]];
                    if (sig[a] < 0) sig[a] = b; else if (sig[a] != b) st = false;
                }
                if (!st) continue;
                int seen = 0; bool inj = true;
                for (int k = 0; k < K0; k++) { if (seen >> sig[k] & 1) inj = false; seen |= 1 << sig[k]; }
                if (!inj) continue;
                for (int mu = 0; mu < 16; mu++)
                for (int c4 = 0; c4 < 2; c4++) {
                    if (u1 == 1 && u2 == 2 && u3 == 4 && u4 == 8 && c == 0 && sw == 0 && mu == 0 && c4 == 0) continue;
                    array<uint8_t, 32> hi, sg;
                    for (int j = 30; j < 62; j++) {
                        int y = (j / 2 + 1) - 16, b = j % 2;
                        int a2 = 16 + (Ma[y] ^ mu);
                        int b2 = b ^ par(y & c) ^ c4 ^ sw;
                        hi[2 * (a2 - 1) + b2 - 30] = (uint8_t)j;
                    }
                    for (int k = 0; k < 32; k++) sg[k] = k < K0 ? (uint8_t)sig[k] : 0;
                    R.hinv.push_back(hi); R.sigma.push_back(sg);
                }
            }
        }
    }
}

struct Worker {
    int asg[NLAB], K, K0;
    struct FS { u32 idx; int8_t k, j; int8_t map[64]; } fr[140];
    u32 fub[140];
    i64 hFS[30], hEx[30], hUB[30], S, h0U; int hcnt[30];
    i64 hPE[30], Seff = 0, grpV = 0; u32 grpMask = 0;
    bool usePE = true, useGrp = true, useGrp2 = false, useDir = true, useBatch = true;
    bool usePE2 = false, useFilter = true, useEvenGrp = false, forceAll = false;
    int dirFrom = 51, greedyUn = 16, maxKc = 14, grp2MaxUn = 6;
    u64 peEvals = 0, grpEvals = 0, grp2Evals = 0, dirEvals = 0;
    u64 pePrune = 0, grpPrune = 0, grp2Prune = 0, dirPrune = 0, prePrune = 0, pre2Prune = 0;
    u64 tsc[5] = {0, 0, 0, 0, 0}; // 0=frames+RMQ, 1=PE, 2=coupled, 3=batchParent, 4=direct+lex
    u32 rootFN[15];
    struct Und { u32 idx; int8_t k, j, newmap; u32 fub; } und[NLAB][35];
    struct HS { i64 hFS[30], hEx[30], hUB[30], hPE[30], S, grpV; u32 grpMask; int hcnt[30]; int K; } hsave[NLAB];
    u64 nodes = 0, leaves = 0, viol = 0, hypExact = 0, consistencyFail = 0, symPruned = 0;
    i128 bestNum = 0; int bestK = 0; vector<int> bestAsg;
    int8_t hmap[30][64]; int hk[30], hpos[30], lvl[30]; u128 hkey[30];
    size_t hlo[30], hhi[30];
    struct HU { int8_t newmap; int hk, hpos, lvl; u128 key; size_t lo, hi; } hund[NLAB][15];
    u64 dPush[NLAB] = {0}, dAlive[NLAB] = {0};
    FILE* leafOut = nullptr;
    int chkLeft = 0; u64 chkEvery = 1;
    const Root* curRoot = nullptr;
    vector<u64> rootNodes;

    struct PairEntry {
        u64 owner; bool tried, valid, tieOk; int Kh; int8_t mp[64];
        u64 B; u32 D0[PB_MAXK + 1], D1[PB_MAXK + 1], TC[PB_MAXK + 1]; u32 Tie[PB_MAXK][PB_MAXK];
        i64 tail1, tail2;
        u64 b0[1 << (PB_MAXK - 6)], b1[1 << (PB_MAXK - 6)];
    };
    PairEntry* pb = nullptr;
    u64 ser[NLAB], serCtr = 0;
    inline PairEntry& pbAt(int e, int t) { return pb[((e - 30) >> 1) * 15 + t]; }
    inline PairEntry& pbOwn(int i, int t) {
        int e = i & ~1; PairEntry& E = pbAt(e, t); u64 own = ser[e - 1];
        if (E.owner != own) { E.owner = own; E.tried = false; E.valid = false; E.tieOk = false; }
        return E;
    }

    uint8_t argBuf[2][1 << 14]; int8_t mpBuf[2][64]; int kcBuf[2]; u32 Ntab32[15][32];

    void initLevels() {
        size_t totalK = allKeys.size();
        for (int h = 0; h < 30; h++) {
            memset(hmap[h], -1, 64); hk[h] = 0; u128 key = 0;
            for (int p = 0; p < 14; p++) {
                int g = asg[g4[h][p]];
                if (hmap[h][g] < 0) hmap[h][g] = hk[h]++;
                key |= (u128)min<int>(hmap[h][g], 15) << (4 * (29 - p) + 8);
            }
            hkey[h] = key; hpos[h] = 14; hlo[h] = 0; hhi[h] = totalK;
            lvl[h] = (hk[h] > 16 || !nlev) ? nlev : narrowLevel(hkey[h], 14, hlo[h], hhi[h]);
        }
    }

    void recomputeS() {
        i64 s = h0U;
        for (int h = 0; h < 30; h++) {
            i64 ub = min(h0U, hFS[h] * 1024);
            i64 sl = 1244160 - hFS[h];
            if (sl >= 0 && sl < gsz) ub = min(ub, gstar[sl]);
            if (nlev) ub = min(ub, capVal[lvl[h]]);
            ub = min(ub, hPE[h]);
            if (hEx[h] >= 0) ub = min(ub, hEx[h]);
            hUB[h] = ub; s += ub;
        }
        S = s;
    }

    i64 peCap(int h, int i) {
        peEvals++;
        int mp[64]; memset(mp, -1, sizeof mp); int Kh = 0, np = 0; uint16_t vec[30][16];
        for (int t = 0; t < 30; t++) {
            int lab = hypLab[h][t]; if (lab > i) break;
            int g = asg[lab];
            if (mp[g] < 0) { mp[g] = Kh; memset(vec[Kh], 0, sizeof vec[Kh]); Kh++; }
            for (int x = 0; x < 16; x++) vec[mp[g]][x] += HV[h][t][x];
            np++;
        }
        if (Kh > 20) return INT64_MAX / 64;
        u64 M = evalM16_avx2(Kh, vec);
        int un = 30 - np, p1 = (i >= 30 && i % 2 == 0 && dpos[h][i] >= 0) ? 1 : 0, p2 = (un - p1) / 2;
        return (i64)M * 7 * ((i64)1 << (24 - Kh)) + (i64)p2 * 88080384LL + (i64)p1 * 58720256LL;
    }

    // Fast coupled bound: uses single-register 32xuint8 AVX2 whenever total #hyperplanes <= 16 (max count <= 16*15=240 < 255)!
    i64 coupledGeneric(u32 A, bool includeRoot, int i, uint8_t* arg = nullptr, int8_t* mpOut = nullptr, int* KcOut = nullptr) {
        int nh = (includeRoot ? 1 : 0) + __builtin_popcount(A);
        int mp[64]; memset(mp, -1, sizeof mp); int Kc = 0;
        u64 M;
        if (nh <= 16) {
            alignas(32) static thread_local uint8_t vec8[64][32];
            for (int lab = 0; lab <= i; lab++) {
                int w = (includeRoot && lab < 30 ? 1 : 0) + __builtin_popcount(A & hypOfLab[lab]);
                if (!w) continue;
                int g = asg[lab];
                if (mp[g] < 0) {
                    if (Kc == maxKc) return -1;
                    mp[g] = Kc; memset(vec8[Kc], 0, 32); Kc++;
                }
                uint8_t* d = vec8[mp[g]]; const uint8_t* c = GV5_u8[lab];
                uint8_t wb = (uint8_t)w;
                for (int x = 0; x < 32; x++) d[x] += (uint8_t)(wb * c[x]);
            }
            if (includeRoot) grpEvals++; else grp2Evals++;
            M = arg ? evalM32arg_u8_avx2(Kc, vec8, arg) : evalM32_u8_avx2(Kc, vec8);
        } else {
            alignas(32) static thread_local uint16_t vec[64][32];
            for (int lab = 0; lab <= i; lab++) {
                int w = (includeRoot && lab < 30 ? 1 : 0) + __builtin_popcount(A & hypOfLab[lab]);
                if (!w) continue;
                int g = asg[lab];
                if (mp[g] < 0) {
                    if (Kc == maxKc) return -1;
                    mp[g] = Kc; memset(vec[Kc], 0, 64); Kc++;
                }
                uint16_t* d = vec[mp[g]]; const uint16_t* c = GV5[lab];
                for (int x = 0; x < 32; x++) d[x] += (uint16_t)(w * c[x]);
            }
            if (includeRoot) grpEvals++; else grp2Evals++;
            M = arg ? evalM32arg_avx2(Kc, vec, arg) : evalM32_avx2(Kc, vec);
        }
        if (mpOut) { for (int g = 0; g < 64; g++) mpOut[g] = (int8_t)mp[g]; *KcOut = Kc; }
        i64 v = (i64)M * 7 * ((i64)1 << (24 - Kc));
        for (int h = 0; h < 30; h++) if (A >> h & 1) {
            int un = 16 - hcnt[h], p1 = (i >= 30 && i % 2 == 0 && dpos[h][i] >= 0) ? 1 : 0, p2 = (un - p1) / 2;
            v += (i64)p2 * 88080384LL + (i64)p1 * 58720256LL;
        }
        return v;
    }

    i64 lbMarg_avx2(int h, int i, const int8_t* mpA, int Kc) const {
        __m256i a1[4], a2[4];
        for (int q = 0; q < 4; q++) { a1[q] = _mm256_setzero_si256(); a2[q] = _mm256_setzero_si256(); }
        for (int t = 0; t < 30; t++) {
            int lab = hypLab[h][t]; if (lab > i) break;
            int g = mpA[asg[lab]];
            const u32* src = g >= 0 ? Ntab32[g] : Ntab32[Kc];
            __m256i* acc = g >= 0 ? a1 : a2;
            const u32* msk = cov5Mask[lab];
            for (int q = 0; q < 4; q++) {
                __m256i v = _mm256_and_si256(_mm256_loadu_si256((const __m256i*)(src + 8 * q)),
                                             _mm256_load_si256((const __m256i*)(msk + 8 * q)));
                acc[q] = _mm256_add_epi32(acc[q], v);
            }
        }
        auto hsum4 = [](const __m256i a[4]) -> i64 {
            __m256i s = _mm256_add_epi32(_mm256_add_epi32(a[0], a[1]), _mm256_add_epi32(a[2], a[3]));
            alignas(32) u32 tmp[8]; _mm256_store_si256((__m256i*)tmp, s);
            i64 tot = 0; for (int q = 0; q < 8; q++) tot += tmp[q];
            return tot;
        };
        i64 sa1 = hsum4(a1), sa2 = hsum4(a2);
        int un = 16 - hcnt[h], p1 = (i >= 30 && i % 2 == 0 && dpos[h][i] >= 0) ? 1 : 0, p2 = (un - p1) / 2;
        return sa1 * 7 * ((i64)1 << (24 - Kc)) + sa2 * 7 * ((i64)1 << (23 - Kc)) + (i64)p2 * 88080384LL + (i64)p1 * 58720256LL;
    }

    inline i64 grpBound() const {
        if (!grpMask) return S;
        i64 s = grpV;
        for (int h = 0; h < 30; h++) if (!(grpMask >> h & 1)) s += hUB[h];
        return s;
    }

    i64 directS(int i) {
        int limK = (i >= 53) ? 16 : 14;
        if (K > limK) return INT64_MAX;
        dirEvals++;
        alignas(32) static thread_local uint8_t vec8[64][32];
        memset(vec8, 0, sizeof(vec8[0]) * K);
        for (int lab = 0; lab <= i; lab++) for (int x = 0; x < 32; x++) vec8[asg[lab]][x] += GV5_u8[lab][x];
        u64 M = evalM32_u8_avx2(K, vec8);
        int p1 = (i % 2 == 0) ? 1 : 0, p2 = (61 - i - p1) / 2;
        return (i64)M * 105 * ((i64)1 << (24 - K)) + (i64)p2 * 1321205760LL + (i64)p1 * 880803840LL;
    }

    void fillPair(int e, int t) {
        PairEntry& E = pbAt(e, t); E.tried = true; E.valid = false; E.tieOk = false;
        int h = HofL[e][t]; int q = (dpos[h][e] - 14) / 2;
        int mp[64]; memset(mp, -1, sizeof mp); int Kh = 0, np = 0; uint16_t vec[30][16];
        for (int u = 0; u < 30; u++) {
            int lab = hypLab[h][u]; if (lab >= e) break;
            int g = asg[lab];
            if (mp[g] < 0) { if (Kh == PB_MAXK) return; mp[g] = Kh; memset(vec[Kh], 0, sizeof vec[Kh]); Kh++; }
            for (int x = 0; x < 16; x++) vec[mp[g]][x] += HVP[h][q][u][x];
            np++;
        }
        E.B = pairEval16(Kh, vec, E.b0, E.b1);
        pbCount(Kh, E.b0, nullptr, E.D0); pbCount(Kh, E.b1, nullptr, E.D1); pbCount(Kh, E.b0, E.b1, E.TC);
        E.Kh = Kh; for (int g = 0; g < 64; g++) E.mp[g] = (int8_t)mp[g];
        int un1 = 30 - (np + 1), un2 = 30 - (np + 2);
        E.tail1 = (i64)((un1 - 1) / 2) * 88080384LL + 58720256LL;
        E.tail2 = (i64)(un2 / 2) * 88080384LL;
        E.valid = true;
    }

    inline i64 pe1(const PairEntry& E, int c) const {
        int g = E.mp[c], K_ = E.Kh;
        return g >= 0 ? (i64)(E.B + E.D0[g]) * 7 * ((i64)1 << (24 - K_)) + E.tail1
                      : (i64)(2 * E.B + E.D0[K_]) * 7 * ((i64)1 << (23 - K_)) + E.tail1;
    }
    i64 pe2(PairEntry& E, int c, int c2) {
        int g = E.mp[c], g2 = E.mp[c2], K_ = E.Kh; u64 M; int Kk;
        if (g >= 0 && g2 >= 0) {
            if (!E.tieOk) {
                for (int a = 0; a < K_; a++) {
                    E.Tie[a][a] = E.TC[a];
                    for (int b = a + 1; b < K_; b++) E.Tie[a][b] = E.Tie[b][a] = pbCount2(K_, E.b0, E.b1, a, b);
                }
                E.tieOk = true;
            }
            M = E.B + E.D0[g] + E.D1[g2] - E.Tie[g][g2]; Kk = K_;
        } else if (g >= 0) { M = 2 * E.B + 2 * (u64)E.D0[g] + E.D1[K_] - E.TC[g]; Kk = K_ + 1; }
        else if (c2 == c) { M = 2 * E.B + ((u64)1 << K_); Kk = K_ + 1; }
        else if (g2 >= 0) { M = 2 * E.B + E.D0[K_] + 2 * (u64)E.D1[g2] - E.TC[g2]; Kk = K_ + 1; }
        else { M = 4 * E.B + 2 * (u64)E.D0[K_] + 2 * (u64)E.D1[K_] - E.TC[K_]; Kk = K_ + 2; }
        return (i64)M * 7 * ((i64)1 << (24 - Kk)) + E.tail2;
    }

    bool initRoot(const Root& R) {
        curRoot = &R;
        if (!pb) {
            pb = (PairEntry*)malloc(sizeof(PairEntry) * 16 * 15);
            for (int q = 0; q < 16 * 15; q++) { pb[q].owner = 0; pb[q].tried = pb[q].valid = pb[q].tieOk = false; }
        }
        ser[29] = ++serCtr;
        for (int i = 0; i < 30; i++) asg[i] = R.rgs[i];
        K0 = K = *max_element(R.rgs.begin(), R.rgs.end()) + 1;
        h0U = exactH4U(asg, rootLab, RV);
        for (int r = 0; r < 15; r++) rootFN[r] = frameNbasis(asg, rootFrameBasis[r]);
        for (int f = 0; f < 140; f++) {
            FS& S_ = fr[f]; memset(S_.map, -1, sizeof S_.map); S_.k = 0; S_.idx = 0;
            for (int p = 0; p < 6; p++) { int g = asg[nrf[f].shared[p]]; if (S_.map[g] < 0) S_.map[g] = S_.k++; S_.idx = childStart[p][S_.idx] + S_.map[g]; }
            S_.j = 6; fub[f] = PMat(6, S_.idx);
        }
        for (int h = 0; h < 30; h++) {
            hFS[h] = rootFN[hypRF[h]]; for (int t = 0; t < 14; t++) hFS[h] += fub[hypNR[h][t]];
            hcnt[h] = 0; hEx[h] = -1; hPE[h] = INT64_MAX / 64;
        }
        grpMask = 0; grpV = 0;
        initLevels();
        recomputeS();
        if (usePE && nlev) {
            for (int h = 0; h < 30; h++) if (lvl[h] == nlev) hPE[h] = min(hPE[h], peCap(h, 29));
            recomputeS();
        }
        Seff = S;
        return S > thr31;
    }

    inline int type(int c) const { return c < K0 ? c : K0; }
    bool lexPrune(int i) {
        if (i - 30 > DSYM || !curRoot) return false;
        int nm[64];
        for (size_t e = 0; e < curRoot->hinv.size(); e++) {
            const auto& hi = curRoot->hinv[e]; const auto& sg = curRoot->sigma[e];
            for (int q = 0; q < 64; q++) nm[q] = -1;
            int nn = 0;
            for (int p = 30; p < i; p++) {
                int pre = hi[p - 30]; if (pre >= i) break;
                int blk = asg[pre], v;
                if (blk < K0) v = sg[blk]; else { if (nm[blk] < 0) nm[blk] = K0 + nn++; v = nm[blk]; }
                if (v < asg[p]) { symPruned++; return true; }
                if (v > asg[p]) break;
            }
        }
        return false;
    }

    // Count how many new blocks hyperplane h would add to block-set mask `usedBlkMask`
    inline int newBlocksFor(int h, int i, u64 usedBlkMask) const {
        u64 m = 0;
        for (int t = 14; t < 30; t++) { // labels 0..13 of h are in root (already in usedBlkMask!)
            int lab = hypLab[h][t]; if (lab > i) break;
            m |= (1ull << asg[lab]);
        }
        return __builtin_popcountll(m & ~usedBlkMask);
    }

    bool push(int i, int c) {
        nodes++; dPush[i]++; ser[i] = ++serCtr;
        u64 t0 = __rdtsc();
        HS& H = hsave[i];
        memcpy(H.hFS, hFS, sizeof hFS); memcpy(H.hEx, hEx, sizeof hEx); memcpy(H.hUB, hUB, sizeof hUB);
        memcpy(H.hPE, hPE, sizeof hPE); memcpy(H.hcnt, hcnt, sizeof hcnt);
        H.S = S; H.grpV = grpV; H.grpMask = grpMask; H.K = K;
        int t = 0;
        for (int f : FofL[i]) {
            FS& F = fr[f]; Und& U = und[i][t++];
            U.idx = F.idx; U.k = F.k; U.j = F.j; U.newmap = 0; U.fub = fub[f];
            int lc = F.map[c]; if (lc < 0) { lc = F.k; F.map[c] = lc; F.k++; U.newmap = 1; }
            F.idx = childStart[F.j][F.idx] + lc; F.j++;
            u32 v = PMat(F.j, F.idx);
            i64 d = (i64)v - (i64)fub[f]; fub[f] = v;
            for (int q = 0; q < 3; q++) hFS[nrf[f].hyp[q]] += d;
        }
        asg[i] = c; if (c == K) K++;
        {
            int t2 = 0;
            for (int h : HofL[i]) {
                HU& V = hund[i][t2++];
                V.hk = hk[h]; V.hpos = hpos[h]; V.lvl = lvl[h]; V.key = hkey[h]; V.lo = hlo[h]; V.hi = hhi[h]; V.newmap = 0;
                int p = hpos[h];
                int id = hmap[h][c]; if (id < 0) { id = hk[h]++; hmap[h][c] = id; V.newmap = 1; }
                if (id > 15) lvl[h] = nlev; else hkey[h] |= (u128)id << (4 * (29 - p) + 8);
                hpos[h] = p + 1;
                if (lvl[h] < nlev) lvl[h] = narrowLevel(hkey[h], hpos[h], hlo[h], hhi[h]);
            }
        }
        bool ok = true;
        for (int h : HofL[i]) {
            if (++hcnt[h] == 16) {
                hypExact++;
                hEx[h] = exactH4U(asg, hypLab[h], HV[h]);
                if (hEx[h] > h0U) ok = false;
            }
        }
        recomputeS();
        bool res = ok && S > thr31;
        u64 t1 = __rdtsc(); tsc[0] += t1 - t0;
        if ((res || forceAll) && usePE && nlev) {
            bool ch = false;
            for (int t3 = 0; t3 < 15; t3++) {
                int h = HofL[i][t3];
                if (lvl[h] == nlev && hcnt[h] < 16) {
                    i64 pe; bool got = false;
                    if (useBatch) {
                        PairEntry& E = pbOwn(i, t3);
                        if (!E.tried) fillPair(i & ~1, t3);
                        if (E.valid) { pe = (i & 1) ? pe2(E, asg[i - 1], c) : pe1(E, c); got = true; }
                    }
                    if (!got) pe = peCap(h, i);
                    if (pe < hPE[h]) { hPE[h] = pe; ch = true; }
                }
            }
            if (ch) { recomputeS(); if (res && !(S > thr31)) { res = false; pePrune++; } }
        }
        Seff = min(S, grpBound());
        if (res && !(Seff > thr31)) { res = false; grpPrune++; }
        u64 t2 = __rdtsc(); tsc[1] += t2 - t1;
        if ((res || forceAll) && useGrp && ok && (useEvenGrp || (i & 1) || forceAll)) {
            u32 A = grpMask;
            for (int h = 0; h < 30; h++) if (hcnt[h] == 16 || (lvl[h] == nlev && hPE[h] <= hUB[h])) A |= 1u << h;
            if (A) {
                // Ensure A fits in maxKc: if full A exceeds maxKc, keep subset prioritizing complete/fewest-unplaced!
                auto buildFitA = [&](u32 rawA) -> u32 {
                    u64 bm = (1ull << K0) - 1;
                    for (int lab = 30; lab <= i; lab++) if (rawA & hypOfLab[lab]) bm |= (1ull << asg[lab]);
                    if (__builtin_popcountll(bm) <= maxKc) return rawA;
                    int list[30], nl = 0;
                    for (int h = 0; h < 30; h++) if (rawA >> h & 1) list[nl++] = h;
                    sort(list, list + nl, [&](int a, int b) {
                        return hcnt[a] != hcnt[b] ? hcnt[a] > hcnt[b] : hUB[a] > hUB[b];
                    });
                    u32 fit = 0; u64 curm = (1ull << K0) - 1;
                    for (int q = 0; q < nl; q++) {
                        int h = list[q]; u64 hm = 0;
                        for (int u = 14; u < 30; u++) { int lab = hypLab[h][u]; if (lab > i) break; hm |= (1ull << asg[lab]); }
                        if (__builtin_popcountll(curm | hm) <= maxKc) { fit |= 1u << h; curm |= hm; }
                    }
                    return fit;
                };
                A = buildFitA(A);
                if (A) {
                    int cur = 0; bool nOk = false;
                    i64 v = useFilter ? coupledGeneric(A, true, i, argBuf[0], mpBuf[0], &kcBuf[0]) : coupledGeneric(A, true, i);
                    if (v >= 0) {
                        i64 rest = 0; for (int h = 0; h < 30; h++) if (!(A >> h & 1)) rest += hUB[h];
                        i64 sBest = v + rest; u32 Abest = A; i64 vBest = v;
                        if (greedyUn > 0 && (sBest > thr31 || forceAll)) {
                            // Build single sorted candidate list: 0-new-blocks first, then fewest unplaced, then highest cap!
                            u64 usedM = 0;
                            for (int g = 0; g < K; g++) if (mpBuf[cur][g] >= 0) usedM |= (1ull << g);
                            int cands[30], nc = 0;
                            int cKey[30];
                            for (int h = 0; h < 30; h++) {
                                if ((Abest >> h & 1) || 16 - hcnt[h] > greedyUn) continue;
                                int nb = newBlocksFor(h, i, usedM);
                                if (kcBuf[cur] + nb > maxKc) continue;
                                cands[nc] = h;
                                cKey[h] = (nb << 8) + ((16 - hcnt[h]) << 2) + ((hypOfLab[i] >> h & 1) ? 0 : 1);
                                nc++;
                            }
                            sort(cands, cands + nc, [&](int a, int b) {
                                if (cKey[a] != cKey[b]) return cKey[a] < cKey[b];
                                return hUB[a] > hUB[b];
                            });
                            for (int q = 0; q < nc && (sBest > thr31 || forceAll); q++) {
                                int h = cands[q];
                                if (useFilter) {
                                    if (!nOk) { buildN32(kcBuf[cur], argBuf[cur], Ntab32); nOk = true; }
                                    if (lbMarg_avx2(h, i, mpBuf[cur], kcBuf[cur]) >= hUB[h]) continue;
                                }
                                u32 A2 = Abest | (1u << h);
                                i64 v2 = useFilter ? coupledGeneric(A2, true, i, argBuf[cur ^ 1], mpBuf[cur ^ 1], &kcBuf[cur ^ 1])
                                                   : coupledGeneric(A2, true, i);
                                if (v2 < 0) continue;
                                i64 s2 = v2 + (sBest - vBest) - hUB[h];
                                if (s2 < sBest) { sBest = s2; Abest = A2; vBest = v2; cur ^= 1; nOk = false; }
                            }
                        }
                        if (sBest < grpBound()) { grpMask = Abest; grpV = vBest; }
                    }
                    Seff = min(S, grpBound());
                    if (res && !(Seff > thr31)) { res = false; grpPrune++; }
                }
            }
            if ((res || forceAll) && useGrp2 && grpMask && i >= 37) {
                u32 B = 0;
                for (int h = 0; h < 30; h++) {
                    if (grpMask >> h & 1) continue;
                    if (hcnt[h] == 16 || (lvl[h] == nlev && hPE[h] <= hUB[h]) || (16 - hcnt[h] <= grp2MaxUn))
                        B |= 1u << h;
                }
                if (__builtin_popcount(B) >= 2) {
                    i64 vB = coupledGeneric(B, false, i);
                    if (vB >= 0) {
                        i64 s2 = grpV + vB;
                        u32 used = grpMask | B;
                        for (int h = 0; h < 30; h++) if (!(used >> h & 1)) s2 += hUB[h];
                        if (s2 < Seff) Seff = s2;
                        if (res && !(Seff > thr31)) { res = false; grp2Prune++; }
                    }
                }
            }
        }
        u64 t3 = __rdtsc(); tsc[2] += t3 - t2;
        if ((res || forceAll) && useDir && i >= dirFrom && i < 61) {
            i64 sd = directS(i); if (sd < Seff) Seff = sd;
            if (res && !(Seff > thr31)) { res = false; dirPrune++; }
        }
        if (res && chkLeft > 0 && (nodes % chkEvery) == 0) {
            chkLeft--;
            u32 A = grpMask ? grpMask : (u32)((nodes * 2654435761u) & 0x3FFFFFFFu);
            u32 B = 0;
            for (int h = 0; h < 30; h++) if (!(A >> h & 1) && (16 - hcnt[h] <= grp2MaxUn)) B |= 1u << h;
            printf("CHK %d |", i); for (int q = 0; q <= i; q++) printf(" %d", asg[q]);
            printf(" | %u %lld | %u %lld | %lld |",
                   A, (long long)coupledGeneric(A, true, i),
                   B, (long long)(__builtin_popcount(B) >= 2 ? coupledGeneric(B, false, i) : -1),
                   (long long)(K <= 16 ? directS(i) : -1));
            for (int h = 0; h < 30; h++) printf(" %d:%lld", hypNormal[h], (long long)peCap(h, i));
            printf("\n");
        }
        tsc[4] += __rdtsc() - t3;
        if (res) dAlive[i]++;
        return res;
    }

    void pop(int i) {
        {
            int t2 = 0;
            for (int h : HofL[i]) {
                HU& V = hund[i][t2++];
                if (V.newmap) hmap[h][asg[i]] = -1;
                hk[h] = V.hk; hpos[h] = V.hpos; lvl[h] = V.lvl; hkey[h] = V.key; hlo[h] = V.lo; hhi[h] = V.hi;
            }
        }
        int t = 0;
        for (int f : FofL[i]) {
            Und& U = und[i][t++]; FS& F = fr[f];
            if (U.newmap) F.map[asg[i]] = -1;
            F.idx = U.idx; F.k = U.k; F.j = U.j; fub[f] = U.fub;
        }
        HS& H = hsave[i];
        memcpy(hFS, H.hFS, sizeof hFS); memcpy(hEx, H.hEx, sizeof hEx); memcpy(hUB, H.hUB, sizeof hUB);
        memcpy(hPE, H.hPE, sizeof hPE); memcpy(hcnt, H.hcnt, sizeof hcnt);
        S = H.S; grpV = H.grpV; grpMask = H.grpMask; K = H.K;
    }

    void leaf() {
        leaves++;
        alignas(32) uint8_t vec8[64][32]; memset(vec8, 0, sizeof(vec8[0]) * K);
        for (int i = 0; i < NLAB; i++) for (int x = 0; x < 32; x++) vec8[asg[i]][x] += GV5_u8[i][x];
        u64 M = evalM32_u8_avx2(K, vec8);
        if ((i128)M * ((i128)UNIT_H * 105) > (i128)S * ((i128)1 << (K + 1))) consistencyFail++;
        if ((i128)M * ((i128)UNIT_H * 105) > (i128)min(S, grpBound()) * ((i128)1 << (K + 1))) consistencyFail++;
        if ((i128)M << bestK > bestNum << K || bestAsg.empty()) { bestNum = M; bestK = K; bestAsg.assign(asg, asg + NLAB); }
        if ((i128)M * tauDen > (i128)tauNum * 62 * ((i128)1 << K)) viol++;
        if (leafOut) {
            fprintf(leafOut, "%llu %d %.9f", (unsigned long long)M, K, (double)M / (62.0 * (double)(1ull << K)));
            for (int i = 0; i < NLAB; i++) fprintf(leafOut, " %d", asg[i]);
            fprintf(leafOut, "\n");
        }
    }

    void dfs(int i, u64 allowedMask = ~0ull) {
        if (i == NLAB) { leaf(); return; }
        int t30 = i > 30 ? type(asg[30]) : 0;
        bool pre = useBatch && usePE && nlev && !forceAll;
        int nValid = 0;
        int validT[15];
        if (pre && !(i & 1)) {
            u64 t0 = __rdtsc();
            for (int t = 0; t < 15; t++) {
                int h = HofL[i][t];
                if (lvl[h] == nlev) {
                    PairEntry& E = pbOwn(i, t);
                    if (!E.tried) fillPair(i, t);
                    if (E.valid) validT[nValid++] = t;
                }
            }
            tsc[3] += __rdtsc() - t0;
        }
        i64 gB = grpBound();
        for (int c = 0; c <= K; c++) {
            if (!((allowedMask >> c) & 1)) continue;
            if (i > 30 && type(c) < t30) continue;
            u64 nextMask = ~0ull;
            if (pre) {
                if (!(i & 1)) {
                    if (nValid > 0) {
                        i64 dS = 0, dG = 0;
                        for (int q = 0; q < nValid; q++) {
                            int t = validT[q]; PairEntry& E = pbAt(i, t); int h = HofL[i][t];
                            i64 pe = pe1(E, c);
                            if (pe < hUB[h]) { dS += hUB[h] - pe; if (!(grpMask >> h & 1)) dG += hUB[h] - pe; }
                        }
                        if (!(min(S - dS, gB - dG) > thr31)) { nodes++; dPush[i]++; prePrune++; continue; }
                        if (usePE2) {
                            int Knext = (c == K ? K + 1 : K);
                            int t30_next = (i == 30 ? type(c) : t30);
                            u64 mask2 = 0;
                            for (int c2 = 0; c2 <= Knext; c2++) {
                                if (type(c2) < t30_next) continue;
                                i64 dS2 = 0, dG2 = 0;
                                for (int q = 0; q < nValid; q++) {
                                    int t = validT[q]; PairEntry& E = pbAt(i, t); int h = HofL[i][t];
                                    i64 pe = pe2(E, c, c2);
                                    if (pe < hUB[h]) { dS2 += hUB[h] - pe; if (!(grpMask >> h & 1)) dG2 += hUB[h] - pe; }
                                }
                                if (min(S - dS2, gB - dG2) > thr31) mask2 |= (1ull << c2);
                            }
                            if (!mask2) { nodes++; dPush[i]++; pre2Prune++; continue; }
                            nextMask = mask2;
                        }
                    }
                } else {
                    i64 dS = 0, dG = 0;
                    for (int t = 0; t < 15; t++) {
                        PairEntry& E = pbAt(i & ~1, t);
                        if (E.owner != ser[(i & ~1) - 1] || !E.valid) continue;
                        int h = HofL[i][t]; i64 pe = pe2(E, asg[i - 1], c);
                        if (pe < hUB[h]) { dS += hUB[h] - pe; if (!(grpMask >> h & 1)) dG += hUB[h] - pe; }
                    }
                    if (!(min(S - dS, gB - dG) > thr31)) { nodes++; dPush[i]++; prePrune++; continue; }
                }
            }
            if (push(i, c) && !lexPrune(i + 1)) dfs(i + 1, !(i & 1) ? nextMask : ~0ull);
            pop(i);
        }
    }

    long pairSelfTest(long& ncmp) {
        mt19937 rng(20261210); long bad = 0; ncmp = 0;
        PairEntry* Ep = (PairEntry*)malloc(sizeof(PairEntry)); PairEntry& E = *Ep;
        for (int it = 0; it < 400; it++) {
            int K_ = 1 + rng() % 10; uint16_t vec[16][16]; memset(vec, 0, sizeof vec);
            int hi = 1 + rng() % 4;
            for (int k = 0; k < K_; k++) for (int x = 0; x < 16; x++) vec[k][x] = rng() % (hi + 1);
            E.B = pairEval16(K_, vec, E.b0, E.b1);
            pbCount(K_, E.b0, nullptr, E.D0); pbCount(K_, E.b1, nullptr, E.D1); pbCount(K_, E.b0, E.b1, E.TC);
            E.Kh = K_; E.tieOk = false; E.tail1 = E.tail2 = 0;
            for (int g = 0; g < 64; g++) E.mp[g] = g < K_ ? (int8_t)g : (int8_t)-1;
            auto ref = [&](int g, int g2) -> i64 {
                uint16_t v[18][16]; memset(v, 0, sizeof v); memcpy(v, vec, sizeof(uint16_t) * 16 * K_);
                int used = max(K_, g + 1);
                for (int x = 0; x < 8; x++) v[g][x] += 1;
                if (g2 >= 0) { for (int x = 8; x < 16; x++) v[g2][x] += 1; used = max(used, g2 + 1); }
                return (i64)evalM16_avx2(used, v) * 7 * ((i64)1 << (24 - used));
            };
            for (int g = 0; g <= K_; g++) {
                ncmp++; if (pe1(E, g) != ref(g, -1)) bad++;
                for (int g2 = 0; g2 <= K_ + (g == K_ ? 1 : 0); g2++) { ncmp++; if (pe2(E, g, g2) != ref(g, g2)) bad++; }
            }
        }
        free(Ep);
        return bad;
    }
};

struct Task { int root; vector<int> pre; };

u64 evalM32_scalar(int K, const uint16_t (*vec)[32]) {
    u64 tot = 0;
    for (u64 m = 0; m < (1ull << K); m++) {
        u32 mx = 0;
        for (int x = 0; x < 32; x++) {
            u32 s = 0; for (int k = 0; k < K; k++) if ((m >> k) & 1) s += vec[k][x];
            if (s > mx) mx = s;
        }
        tot += mx;
    }
    return tot;
}

int main(int argc, char** argv) {
    if (argc < 11) {
        fprintf(stderr, "usage: bb5_fast d3dir tauNum tauDen rootsfile envfile Lenv listsbin floorM outprefix D [maxTasks]\n");
        return 1;
    }
    string dir = argv[1];
    bool pathMode = (string(argv[2]) == "path");
    tauNum = pathMode ? 4788 : atoll(argv[2]);
    tauDen = pathMode ? 13440 : atoll(argv[3]);
    string rf = argv[4];
    string envf = argv[5];
    int Lenv = atoi(argv[6]);
    string listf = argv[7];
    int floorM = atoi(argv[8]);
    string outp = argv[9];
    int D = atoi(argv[10]);
    long maxTasks = argc > 11 ? atol(argv[11]) : -1;

    thr31 = (i64)(((i128)31 * (i128)tauNum * (i128)UNIT_H * (i128)105) / (i128)tauDen);

    buildLevels(); buildGeometry();
    Ntab = (u32*)malloc(4 * C[NL]); PMall = (u32*)malloc(4 * PMoff[NL]);
    { FILE* f = fopen((dir + "/Ntab.bin").c_str(), "rb"); if (fread(Ntab, 4, C[NL], f) != C[NL]) return 2; fclose(f); }
    { FILE* f = fopen((dir + "/PM.bin").c_str(), "rb"); if (fread(PMall, 4, PMoff[NL], f) != PMoff[NL]) return 2; fclose(f); }

    // Startup self-tests: u16 + u8 AVX2 evaluators + argmax + pair tables!
    {
        mt19937 rng(77); long bad = 0, bad8 = 0;
        for (int t = 0; t < 200; t++) {
            int K = 1 + rng() % 11;
            alignas(32) static uint16_t v[64][32];
            alignas(32) static uint8_t v8[64][32];
            int limv = max(1, 240 / K);
            for (int k = 0; k < K; k++) for (int x = 0; x < 32; x++) { v[k][x] = rng() % limv; v8[k][x] = (uint8_t)v[k][x]; }
            u64 ref = evalM32_scalar(K, v);
            if (ref != evalM32_avx2(K, v)) bad++;
            if (ref != evalM32_u8_avx2(K, v8)) bad8++;
            static uint8_t arg16[1 << 11], arg8[1 << 11];
            if (ref != evalM32arg_avx2(K, v, arg16)) bad++;
            if (ref != evalM32arg_u8_avx2(K, v8, arg8)) bad8++;
            int r = K < 4 ? K : 4, outer = K - r;
            for (int q = 0; q < 32; q++) {
                u32 idx = rng() % (1u << K); int sum[32] = {0};
                for (int p = 0; p < K; p++) if (idx >> p & 1) { int blk = p < r ? outer + p : p - r; for (int x = 0; x < 32; x++) sum[x] += v[blk][x]; }
                int bx = 0; for (int x = 1; x < 32; x++) if (sum[x] > sum[bx]) bx = x;
                if (arg16[idx] != bx) bad++;
                if (arg8[idx] != bx) bad8++;
            }
        }
        Worker* W = new Worker(); long ncmp = 0; long pbad = W->pairSelfTest(ncmp); delete W;
        printf("selftest: AVX2-u16 bad=%ld, AVX2-u8 bad=%ld, pairTable bad=%ld (%ld placements)\n", bad, bad8, pbad, ncmp);
        if (bad || bad8 || pbad) return 9;
    }

    // Load envelope g*(s)
    {
        gsz = 256LL * Lenv;
        vector<i64> env(gsz, -1);
        FILE* g = fopen(envf.c_str(), "r");
        long long a, b;
        while (fscanf(g, "%lld %lld", &a, &b) == 2) if (a >= 0 && a < gsz) env[a] = max(env[a], (i64)b);
        fclose(g);
        gstar.assign(gsz, 0);
        i64 run = (i64)(4860 - Lenv) << 18;
        for (i64 i = gsz - 1; i >= 0; i--) { run = max(run, env[i]); gstar[i] = run; }
    }

    // Load pre-sorted H5LS binary
    {
        FILE* f = fopen(listf.c_str(), "rb");
        if (!f) { fprintf(stderr, "cannot open %s\n", listf.c_str()); return 5; }
        i64 floorU = (i64)floorM << 18;
        char magic[4];
        if (fread(magic, 1, 4, f) != 4 || memcmp(magic, "H5LS", 4) != 0) { fprintf(stderr, "need H5LS format\n"); return 5; }
        uint32_t nl = 0; uint64_t nk = 0;
        if (fread(&nl, 4, 1, f) != 1 || fread(&nk, 8, 1, f) != 1) return 5;
        capVal.resize(nl + 1);
        if (fread(capVal.data(), 8, nl + 1, f) != nl + 1) return 5;
        nlev = (int)nl;
        if (capVal[nlev] != floorU) { fprintf(stderr, "floor mismatch in H5LS\n"); return 6; }
        allKeys.resize(nk); keyLev.resize(nk);
        if (fread(allKeys.data(), 16, nk, f) != nk) return 5;
        if (fread(keyLev.data(), 1, nk, f) != nk) return 5;
        fclose(f);
        size_t nb = nk / BS; blkMin.assign(nb, 255);
        for (size_t i = 0; i < nb * BS; i++) blkMin[i / BS] = min(blkMin[i / BS], keyLev[i]);
        sparse.push_back(blkMin);
        for (int k = 1; (1ull << k) <= nb; k++) {
            vector<uint8_t> r(nb - (1ull << k) + 1);
            for (size_t i = 0; i < r.size(); i++) r[i] = min(sparse[k - 1][i], sparse[k - 1][i + (1ull << (k - 1))]);
            sparse.push_back(r);
        }
        printf("loaded H5LS: %llu keys, %d levels, floor=%d/13440\n", (unsigned long long)nk, nlev, floorM);
    }

    if (pathMode) {
        FILE* f = fopen(rf.c_str(), "r"); int nP = 0; long bad = 0, bad2 = 0, checks = 0;
        Worker* W = new Worker();
        W->forceAll = true; W->dirFrom = 30; W->useEvenGrp = true; W->useGrp2 = true;
        while (true) {
            int p[62]; bool ok = true; for (int i = 0; i < 62; i++) if (fscanf(f, "%d", &p[i]) != 1) { ok = false; break; }
            if (!ok) break;
            nP++;
            i64 fin[30]; for (int h = 0; h < 30; h++) fin[h] = exactH4U(p, hypLab[h], HV[h]);
            alignas(32) uint8_t vec8[64][32]; memset(vec8, 0, sizeof vec8); int K = 0;
            for (int i = 0; i < 62; i++) { K = max(K, p[i] + 1); for (int x = 0; x < 32; x++) vec8[p[i]][x] += GV5_u8[i][x]; }
            u64 M = evalM32_u8_avx2(K, vec8);
            Root R; R.rgs.assign(p, p + 30);
            W->initRoot(R);
            static mt19937 grng(123); for (int i = 30; i < 62; i++) W->asg[i] = grng() % 9;
            for (int i = 30; i <= 62; i++) {
                checks++;
                for (int h = 0; h < 30; h++) if (fin[h] >= 0 && W->hUB[h] < fin[h]) bad++;
                if ((i128)W->S * ((i128)1 << K) < (i128)M * ((i128)1 << 24) * 105) bad++;
                if ((i128)W->Seff * ((i128)1 << K) < (i128)M * ((i128)1 << 24) * 105) bad2++;
                if (i < 62) W->push(i, p[i]);
            }
            for (int i = 61; i >= 30; i--) W->pop(i);
        }
        delete W; fclose(f);
        printf("path check: %d partitions, %ld node checks, %ld cap/S violations, %ld Seff violations\n", nP, checks, bad, bad2);
        return (bad || bad2) ? 10 : 0;
    }

    int nth = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : (int)max(1u, thread::hardware_concurrency());
    {
        if (getenv("DSYM")) DSYM = atoi(getenv("DSYM"));
        FILE* f = fopen(rf.c_str(), "r");
        i64 hU; unsigned long long M; int K, sz;
        while (fscanf(f, "%lld %llu %d %d", (long long*)&hU, &M, &K, &sz) == 4) {
            Root R; R.hU = hU; R.rgs.resize(30);
            for (int i = 0; i < 30; i++) if (fscanf(f, "%d", &R.rgs[i]) != 1) return 3;
            if ((i128)hU * (i128)tauDen > (i128)tauNum * (i128)UNIT_H * (i128)105) roots.push_back(std::move(R));
        }
        fclose(f);
        if (DSYM > 0 && !roots.empty()) {
            atomic<size_t> rnext(0); vector<thread> rth;
            for (int t = 0; t < nth; t++) rth.emplace_back([&]() {
                for (;;) { size_t idx = rnext++; if (idx >= roots.size()) break; buildRootSym(roots[idx]); }
            });
            for (auto& x : rth) x.join();
        }
        printf("tau = %lld/%lld = %.9f (%.4f/13440); thr31=%lld; roots=%zu; DSYM=%d\n",
               (long long)tauNum, (long long)tauDen, (double)tauNum / tauDen,
               (double)tauNum * 13440.0 / tauDen, (long long)thr31, roots.size(), DSYM);
    }

    auto configureWorker = [&](Worker* W) {
        W->rootNodes.assign(roots.size(), 0);
        if (getenv("NOPE")) W->usePE = false;
        if (getenv("NOGRP")) W->useGrp = false;
        if (getenv("USEGRP2")) W->useGrp2 = true;
        if (getenv("NODIR")) W->useDir = false;
        if (getenv("NOBATCH")) W->useBatch = false;
        if (getenv("USEPE2")) W->usePE2 = true;
        if (getenv("NOFILTER")) W->useFilter = false;
        if (getenv("USEEVENGRP")) W->useEvenGrp = true;
        if (getenv("DIRFROM")) W->dirFrom = atoi(getenv("DIRFROM"));
        if (getenv("GREEDYUN")) W->greedyUn = atoi(getenv("GREEDYUN"));
        if (getenv("MAXKC")) W->maxKc = atoi(getenv("MAXKC"));
        if (getenv("GRP2UN")) W->grp2MaxUn = atoi(getenv("GRP2UN"));
    };

    // Deterministic task generation (using a fixed clean Worker so every shard generates IDENTICAL task list!)
    vector<Task> tasks;
    {
        Worker* W = new Worker();
        configureWorker(W);
        for (int r = 0; r < (int)roots.size(); r++) {
            if (!W->initRoot(roots[r])) continue;
            vector<int> pre;
            function<void(int)> gen = [&](int i) {
                if (i == 30 + D) { tasks.push_back({r, pre}); return; }
                int t30 = i > 30 ? W->type(W->asg[30]) : 0;
                for (int c = 0; c <= W->K; c++) {
                    if (i > 30 && W->type(c) < t30) continue;
                    if (W->push(i, c) && !W->lexPrune(i + 1)) { pre.push_back(c); gen(i + 1); pre.pop_back(); }
                    W->pop(i);
                }
            };
            gen(30);
        }
        delete W;
    }
    size_t totalTasks = tasks.size();
    u64 tasksHash = 14695981039346656037ULL;
    for (const auto& tk : tasks) {
        tasksHash = (tasksHash ^ (u64)tk.root) * 1099511628211ULL;
        for (int v : tk.pre) tasksHash = (tasksHash ^ (u64)(v + 1)) * 1099511628211ULL;
    }
    printf("total tasks generated (D=%d): %zu tasksHash=%016llx\n", D, totalTasks, (unsigned long long)tasksHash);
    // Strided sharding (SHARD_ID / NUM_SHARDS) for PERFECT load balancing across parallel containers!
    if (getenv("SHARD_ID") && getenv("NUM_SHARDS")) {
        int sid = atoi(getenv("SHARD_ID")), nsh = atoi(getenv("NUM_SHARDS"));
        vector<Task> sub; sub.reserve(totalTasks / nsh + 1);
        for (size_t k = (size_t)sid; k < totalTasks; k += (size_t)nsh) sub.push_back(std::move(tasks[k]));
        tasks = std::move(sub);
        printf("SHARD %d/%d (%zu tasks)\n", sid, nsh, tasks.size());
    } else if (getenv("TLO") && getenv("THI")) {
        long lo = atol(getenv("TLO")), hi = min<long>(atol(getenv("THI")), tasks.size());
        tasks = lo < hi ? vector<Task>(tasks.begin() + lo, tasks.begin() + hi) : vector<Task>();
        printf("CHUNK tasks [%ld,%ld) (%zu tasks)\n", lo, hi, tasks.size());
    }
    if (maxTasks > 0 && (long)tasks.size() > maxTasks) {
        mt19937 rng(42); shuffle(tasks.begin(), tasks.end(), rng); tasks.resize(maxTasks);
        printf("SAMPLING %ld tasks only\n", maxTasks);
    }
    fflush(stdout);

    vector<Worker*> ws(nth);
    atomic<int> next(0), done(0);
    auto t0 = chrono::steady_clock::now();
    vector<thread> th;
    for (int t = 0; t < nth; t++) {
        ws[t] = new Worker();
        configureWorker(ws[t]);
        if (getenv("CHKDUMP") && t == 0) { ws[t]->chkLeft = atoi(getenv("CHKDUMP")); ws[t]->chkEvery = getenv("CHKEVERY") ? atol(getenv("CHKEVERY")) : 1; }
        if (getenv("LEAFOUT")) ws[t]->leafOut = fopen((string(getenv("LEAFOUT")) + "." + to_string(t)).c_str(), "w");
        th.emplace_back([&, t]() {
            Worker& W = *ws[t];
            for (;;) {
                int k = next++;
                if (k >= (int)tasks.size()) break;
                Task& T = tasks[k];
                W.initRoot(roots[T.root]); u64 n0 = W.nodes;
                bool alive = true; int i = 30;
                for (; i < 30 + (int)T.pre.size(); i++) if (!W.push(i, T.pre[i - 30])) { alive = false; i++; break; }
                if (alive) W.dfs(i);
                for (int j = i - 1; j >= 30; j--) W.pop(j);
                W.rootNodes[T.root] += W.nodes - n0;
                ++done;
            }
        });
    }
    for (auto& x : th) x.join();
    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    u64 nodes = 0, leaves = 0, viol = 0, he = 0, cf = 0, sp = 0;
    u64 peP = 0, grpP = 0, grp2P = 0, dirP = 0, preP = 0, pre2P = 0, grpE = 0, grp2E = 0;
    u64 ts[5] = {0, 0, 0, 0, 0};
    Worker* bw = nullptr;
    for (auto w : ws) {
        nodes += w->nodes; leaves += w->leaves; viol += w->viol; he += w->hypExact; cf += w->consistencyFail; sp += w->symPruned;
        peP += w->pePrune; grpP += w->grpPrune; grp2P += w->grp2Prune; dirP += w->dirPrune;
        preP += w->prePrune; pre2P += w->pre2Prune; grpE += w->grpEvals; grp2E += w->grp2Evals;
        for (int q = 0; q < 5; q++) ts[q] += w->tsc[q];
        if (w->leaves && (!bw || ((i128)w->bestNum << bw->bestK) > ((i128)bw->bestNum << w->bestK))) bw = w;
        if (w->leafOut) fclose(w->leafOut);
    }
    double ttot = max(1.0, (double)(ts[0] + ts[1] + ts[2] + ts[3] + ts[4]));
    printf("done in %.2fs (%d threads): nodes=%llu hypExact=%llu leaves=%llu violations(H5>tau)=%llu consistencyFail=%llu\n",
           secs, nth, (unsigned long long)nodes, (unsigned long long)he, (unsigned long long)leaves,
           (unsigned long long)viol, (unsigned long long)cf);
    printf("time split: frames+RMQ=%.1f%% PE=%.1f%% coupled=%.1f%% batchParent=%.1f%% dir+other=%.1f%%\n",
           100.0 * ts[0] / ttot, 100.0 * ts[1] / ttot, 100.0 * ts[2] / ttot, 100.0 * ts[3] / ttot, 100.0 * ts[4] / ttot);
    printf("prunes: pre1=%llu pre2=%llu pe=%llu grp=%llu(evals %llu) grp2=%llu(evals %llu) dir=%llu lex=%llu\n",
           (unsigned long long)preP, (unsigned long long)pre2P, (unsigned long long)peP,
           (unsigned long long)grpP, (unsigned long long)grpE, (unsigned long long)grp2P, (unsigned long long)grp2E,
           (unsigned long long)dirP, (unsigned long long)sp);
    if (bw) {
        printf("best leaf: M=%llu K=%d H5=%.9f (%.4f/13440) asg:",
               (unsigned long long)bw->bestNum, bw->bestK,
               (double)bw->bestNum / (62.0 * (double)(1ull << bw->bestK)),
               (double)bw->bestNum * 13440.0 / (62.0 * (double)(1ull << bw->bestK)));
        for (int x : bw->bestAsg) printf(" %d", x);
        printf("\n");
    }
    return (viol || cf) ? 11 : 0;
}
