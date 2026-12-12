// Super-charged exact d=4 branch-and-bound enumerator (bb4_fast.cpp).
// Enumerates ALL d=4 partitions (up to G4 = AGL(4,2) x C2 symmetry) with H_4(P) > F_M / 13440
// (or > F_U in exact units U = 1 / (2^25 * 105), where 1/13440 = 2^18 U).
//
// 100% EXACT INTEGER ARITHMETIC (ZERO floating-point pruning!):
//   1. Frame prefix-max bound (clamped at N_root): sum_{W=0..14} ub[W] > 256 * (4860 - L),
//      where 4860 - L = F_M (equivalently sum * 1024 > F_U).
//   2. Direct partial-exact H_4 bound using AVX2 16-point pair tables + 2-step pair lookahead:
//      30 H_4(P) <= E max_x c_placed(x) + (3/4)*p2 + (1/2)*p1.
//      In units U: M * 7 * 2^(24-K) + 88080384*p2 + 58720256*p1 > F_U.
//   3. Coupled-frame bound: for any subset G of frames (containing root frame W0 + greedy frames),
//      210 H_4(P) <= E max_x sum_{W in G} c_{placed,W}(x) + sum_{W in G}((3/4)p2_W + (1/2)p1_W)
//                    + sum_{W not in G} 14 F_W(P|_W).
//      In units U: M_G * 2^(24-K_G) + sum_{W in G}(12582912*p2_W + 8388608*p1_W) + sum_{W not in G} 1024*ub[W] > F_U.
//   4. Exact kernel symmetry breaking + lex-leader symmetry breaking under all lifted root stabilizers.
//
// Startup self-tests verify AVX2 evalM16, pairEval16 (pe1/pe2), coupled-frame bound, and path replay!
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32; typedef int64_t i64; typedef __int128 i128;

const int NL = 14;
const i64 UNIT_H = (i64)1 << 25; // U = 1/(2^25 * 105), 1/13440 = 2^18 U = 262144 U
u64 C[NL + 1], PMoff[NL + 1];
vector<u32> childStart[NL];
vector<uint8_t> kval[NL];
u32* Ntab; u32* PMall;
inline u32 PMat(int j, u32 idx) { return j == NL ? Ntab[idx] : PMall[PMoff[j] + idx]; }

uint16_t GV[30][16];
uint16_t GVP[8][30][16]; // for outside pair q = 0..7 (labels 14+2q, 15+2q), points permuted: 0..7 = side 0, 8..15 = side 1
int cpos[14][30];
int frameNormal[14];
vector<int> FL[30];
int sharedPos[14][6];
u32 framesOfLab[30];     // bitmask of all 15 frames (bit 0..13 = non-root f, bit 14 = root frame)
int frameLabs[15][14];   // sorted global labels of each frame (0..13 non-root, 14 = root)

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

void buildFrames() {
    for (int i = 0; i < 30; i++) {
        int a = i / 2 + 1, b = i % 2;
        for (int x = 0; x < 16; x++) GV[i][x] = par(a & x) ^ b;
    }
    for (int q = 0; q < 8; q++) {
        int e = 14 + 2 * q;
        int perm[16], n0 = 0, n1 = 8;
        for (int x = 0; x < 16; x++) {
            if (GV[e][x]) perm[n0++] = x; else perm[n1++] = x;
            assert(GV[e + 1][x] == 1 - GV[e][x]);
        }
        assert(n0 == 8 && n1 == 16);
        for (int i = 0; i < 30; i++)
            for (int p = 0; p < 16; p++) GVP[q][i][p] = GV[i][perm[p]];
    }
    memset(framesOfLab, 0, sizeof framesOfLab);
    for (int i = 0; i < 14; i++) { framesOfLab[i] |= (1u << 14); frameLabs[14][i] = i; }
    int f = 0;
    for (int n = 1; n < 16; n++) {
        if (n == 8) continue;
        frameNormal[f] = n;
        vector<int> out;
        for (int a = 8; a < 16; a++) if (!par(a & n)) out.push_back(a);
        assert(out.size() == 4);
        int w3 = out[0], w1 = out[0] ^ out[1], w2 = out[0] ^ out[2];
        for (int i = 0; i < 30; i++) cpos[f][i] = -1;
        int flc = 0;
        for (int i = 0; i < 30; i++) {
            int a = i / 2 + 1, b = i % 2;
            if (par(a & n)) continue;
            framesOfLab[i] |= (1u << f);
            frameLabs[f][flc++] = i;
            int phi = -1;
            for (int c = 0; c < 8; c++)
                if ((((c & 1) ? w1 : 0) ^ ((c & 2) ? w2 : 0) ^ ((c & 4) ? w3 : 0)) == a) phi = c;
            assert(phi > 0);
            cpos[f][i] = 2 * (phi - 1) + b;
        }
        assert(flc == 14);
        int expect = 6; vector<int> sh;
        for (int i = 0; i < 30; i++) if (cpos[f][i] >= 0) {
            if (i < 14) { assert(cpos[f][i] < 6); sharedPos[f][cpos[f][i]] = i; sh.push_back(i); }
            else { assert(cpos[f][i] == expect); expect++; FL[i].push_back(f); }
        }
        assert(expect == 14 && sh.size() == 6);
        for (int i = 0; i < 30; i++) if (cpos[f][i] >= 0) {
            int ca = cpos[f][i] / 2 + 1, cb = cpos[f][i] % 2;
            for (int x = 0; x < 16; x++) {
                int px = par(w1 & x) | (par(w2 & x) << 1) | (par(w3 & x) << 2);
                assert(GV[i][x] == (par(ca & px) ^ cb));
            }
        }
        f++;
    }
    for (int i = 14; i < 30; i++) assert(FL[i].size() == 7);
    for (int i = 0; i < 30; i++) assert(__builtin_popcount(framesOfLab[i]) == 7);
}

// ---------- AVX2 16-point evaluators ----------
static inline u32 hmin128(__m128i w) { return (u32)_mm_cvtsi128_si32(_mm_minpos_epu16(w)) & 0xFFFF; }
static inline u32 hmin256(__m256i w) {
    __m128i lo = _mm256_castsi256_si128(w);
    __m128i hi = _mm256_extracti128_si256(w, 1);
    return hmin128(_mm_min_epu16(lo, hi));
}

u64 evalM16_scalar(int K, const uint16_t (*vec)[16]) {
    u64 tot = 0;
    for (u64 mask = 0; mask < (1ull << K); mask++) {
        u32 mx = 0;
        for (int x = 0; x < 16; x++) {
            u32 s = 0;
            for (int k = 0; k < K; k++) if ((mask >> k) & 1) s += vec[k][x];
            if (s > mx) mx = s;
        }
        tot += mx;
    }
    return tot;
}

u64 evalM16_avx2(int K, const uint16_t (*vec)[16]) {
    int r = K < 4 ? K : 4, outer = K - r, nin = 1 << r;
    __m256i T[16], P[30];
    T[0] = _mm256_setzero_si256();
    for (int t = 1; t < nin; t++)
        T[t] = _mm256_add_epi16(T[t & (t - 1)], _mm256_loadu_si256((const __m256i*)vec[outer + __builtin_ctz(t)]));
    for (int b = 0; b < outer; b++)
        P[b] = _mm256_loadu_si256((const __m256i*)vec[b]);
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

const int PB_MAXK = 14;
u64 pairEval16(int K, const uint16_t (*vec)[16], u64* b0, u64* b1) {
    int r = K < 4 ? K : 4, outer = K - r, nin = 1 << r;
    __m128i T[16][2], P[30][2];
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
            u32 a = hmin128(_mm_sub_epi16(w0, T[t][0]));
            u32 b = hmin128(_mm_sub_epi16(w1, T[t][1]));
            s += a < b ? a : b;
            m0 |= (u32)(a <= b) << t;
            m1 |= (u32)(b <= a) << t;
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

u64 exactM(const int* asg, int K) {
    uint16_t vec[30][16]; memset(vec, 0, sizeof(vec[0]) * K);
    for (int i = 0; i < 30; i++) for (int x = 0; x < 16; x++) vec[asg[i]][x] += GV[i][x];
    return evalM16_avx2(K, vec);
}

// Target threshold: enumerate ALL d=4 partitions with H4 > F_U (exact units U = 1/(2^25*105)).
// Note frame bound: (sum of 15 frame N_W) * 1024 > F_U  <=>  sum > F_U / 1024 (when 1024 | F_U).
i64 F_U; // exact target in units U
i64 frameThr; // prune when sum of 15 frame ub <= frameThr (where frameThr = floor(F_U / 1024))
bool SYM = true, USE_PE = true, USE_COUPLED = true;
int DSYM = 8;
int PE_FROM = 18;    // pair-table direct H4 bound from even label PE_FROM (18..28)
int CPL_FROM = 19;   // coupled-frame bound from label CPL_FROM
FILE* highF = nullptr; mutex highMu;

struct Root {
    u32 N;
    vector<int> rgs;
    vector<array<uint8_t, 16>> hinv;
    vector<array<uint8_t, 16>> sigma;
};
vector<Root> roots;

void buildRootSym(Root& R) {
    int K0 = *max_element(R.rgs.begin(), R.rgs.end()) + 1;
    for (int u1 = 1; u1 < 8; u1++)
    for (int u2 = 1; u2 < 8; u2++)
    for (int u3 = 1; u3 < 8; u3++) {
        if (u2 == u1 || u3 == u1 || u3 == u2 || u3 == (u1 ^ u2)) continue;
        int us[3] = {u1, u2, u3};
        auto A = [&](int y) { int r = 0; for (int k = 0; k < 3; k++) if (y >> k & 1) r ^= us[k]; return r; };
        for (int c = 0; c < 8; c++)
        for (int sw = 0; sw < 2; sw++) {
            int p[14];
            for (int i = 0; i < 14; i++) {
                int a = i / 2 + 1, b = i % 2;
                p[i] = 2 * (A(a) - 1) + (b ^ par(a & c) ^ sw);
            }
            int sig[16]; memset(sig, -1, sizeof sig); bool st = true;
            for (int i = 0; i < 14 && st; i++) {
                int a = R.rgs[i], b = R.rgs[p[i]];
                if (sig[a] < 0) sig[a] = b; else if (sig[a] != b) st = false;
            }
            if (!st) continue;
            // check injectivity
            int seen = 0; bool inj = true;
            for (int k = 0; k < K0; k++) { if (seen >> sig[k] & 1) inj = false; seen |= 1 << sig[k]; }
            if (!inj) continue;
            for (int mu = 0; mu < 8; mu++)
            for (int c3 = 0; c3 < 2; c3++) {
                if (u1 == 1 && u2 == 2 && u3 == 4 && c == 0 && sw == 0 && mu == 0 && c3 == 0) continue;
                array<uint8_t, 16> hi, sg;
                for (int j = 14; j < 30; j++) {
                    int y = (j / 2 + 1) - 8, b = j % 2;
                    int a2 = 8 + (A(y) ^ mu);
                    int b2 = b ^ par(y & c) ^ c3 ^ sw;
                    hi[2 * (a2 - 1) + b2 - 14] = j;
                }
                for (int k = 0; k < 16; k++) sg[k] = k < K0 ? sig[k] : 0;
                R.hinv.push_back(hi); R.sigma.push_back(sg);
            }
        }
    }
}

struct PairTable {
    int K;
    u64 B;
    u32 D0[PB_MAXK + 1], D1[PB_MAXK + 1], TC[PB_MAXK + 1];
    u32 Tie[PB_MAXK][PB_MAXK];
    bool tieOk;
    i64 tail1, tail2;
    u64 b0[1 << (PB_MAXK - 6)], b1[1 << (PB_MAXK - 6)];

    inline i64 pe1(int c) const {
        return c < K ? (i64)(B + D0[c]) * 7 * ((i64)1 << (24 - K)) + tail1
                     : (i64)(2 * B + D0[K]) * 7 * ((i64)1 << (23 - K)) + tail1;
    }
    inline i64 pe2(int c, int c2) {
        u64 M; int Kk;
        if (c < K && c2 < K) {
            if (!tieOk) {
                for (int a = 0; a < K; a++) {
                    Tie[a][a] = TC[a];
                    for (int b = a + 1; b < K; b++) Tie[a][b] = Tie[b][a] = pbCount2(K, b0, b1, a, b);
                }
                tieOk = true;
            }
            M = B + D0[c] + D1[c2] - Tie[c][c2]; Kk = K;
        } else if (c < K) {
            M = 2 * B + 2 * (u64)D0[c] + D1[K] - TC[c]; Kk = K + 1;
        } else if (c2 == c) {
            M = 2 * B + ((u64)1 << K); Kk = K + 1;
        } else if (c2 < K) {
            M = 2 * B + D0[K] + 2 * (u64)D1[c2] - TC[c2]; Kk = K + 1;
        } else {
            M = 4 * B + 2 * (u64)D0[K] + 2 * (u64)D1[K] - TC[K]; Kk = K + 2;
        }
        return (i64)M * 7 * ((i64)1 << (24 - Kk)) + tail2;
    }
};

struct Worker {
    struct FS { u32 idx; int8_t k, j; int8_t map[32]; } fs[14];
    u32 ub[14];
    int asg[30], K, K0; i64 sum; u32 Nroot;
    struct Und { u32 idx; int8_t k, j, newmap; u32 ub; } und[30][7];
    int oldK[30];
    u64 nodes = 0, leaves = 0, highCnt = 0, pePrune = 0, pe2Prune = 0, cplPrune = 0, symPruned = 0;
    const Root* curRoot = nullptr;
    vector<i64> envMax = vector<i64>(256 * 200, -1);
    PairTable pt[8];
    u64 validC2[8]; // bitmask of surviving c2 for pair q = (e-14)/2

    bool initRoot(const Root& R) {
        curRoot = &R;
        for (int i = 0; i < 14; i++) asg[i] = R.rgs[i];
        K0 = K = *max_element(R.rgs.begin(), R.rgs.end()) + 1;
        Nroot = R.N;
        sum = Nroot;
        for (int f = 0; f < 14; f++) {
            FS& S = fs[f]; memset(S.map, -1, sizeof S.map); S.k = 0; S.idx = 0;
            for (int p = 0; p < 6; p++) {
                int g = asg[sharedPos[f][p]];
                if (S.map[g] < 0) S.map[g] = S.k++;
                S.idx = childStart[p][S.idx] + S.map[g];
            }
            S.j = 6;
            ub[f] = min(PMat(6, S.idx), Nroot);
            sum += ub[f];
        }
        return sum > frameThr;
    }

    // Direct partial-exact H4 bound (units U) when labels 0..i are placed
    i64 directPE4(int i) const {
        if (K > 20) return INT64_MAX / 4;
        uint16_t vec[30][16]; memset(vec, 0, sizeof(vec[0]) * K);
        for (int l = 0; l <= i; l++) for (int x = 0; x < 16; x++) vec[asg[l]][x] += GV[l][x];
        u64 M = evalM16_avx2(K, vec);
        int un = 29 - i;
        int p1 = (i % 2 == 0) ? 1 : 0, p2 = (un - p1) / 2;
        return (i64)M * 7 * ((i64)1 << (24 - K)) + (i64)p2 * 88080384LL + (i64)p1 * 58720256LL;
    }

    // Coupled-frame bound (units U) for mask G of frames (bits 0..13 = non-root f, bit 14 = root frame)
    // Valid for EVERY completion!
    i64 coupledFrames(u32 G, int i) const {
        if (K > 14) return INT64_MAX / 4;
        uint16_t vec[30][16]; memset(vec, 0, sizeof(vec[0]) * K);
        for (int l = 0; l <= i; l++) {
            int w = __builtin_popcount(G & framesOfLab[l]);
            if (!w) continue;
            uint16_t* dst = vec[asg[l]];
            for (int x = 0; x < 16; x++) dst[x] += (uint16_t)(w * GV[l][x]);
        }
        u64 M = evalM16_avx2(K, vec);
        i64 v = (i64)M * ((i64)1 << (24 - K));
        // Add residuals for unplaced labels in frames of G, and ub[f]*1024 for frames not in G
        if (!(G >> 14 & 1)) v += (i64)Nroot * 1024LL;
        for (int f = 0; f < 14; f++) {
            if (G >> f & 1) {
                int un = 14 - fs[f].j;
                int p1 = (i % 2 == 0 && cpos[f][i] >= 0) ? 1 : 0;
                int p2 = (un - p1) / 2;
                v += (i64)p2 * 12582912LL + (i64)p1 * 8388608LL;
            } else {
                v += (i64)ub[f] * 1024LL;
            }
        }
        return v;
    }

    bool push(int i, int c) {
        nodes++;
        i64 s = sum; bool ok = true; int t = 0;
        for (int f : FL[i]) {
            FS& S = fs[f]; Und& U = und[i][t++];
            U.idx = S.idx; U.k = S.k; U.j = S.j; U.ub = ub[f]; U.newmap = 0;
            int lc = S.map[c]; if (lc < 0) { lc = S.k; S.map[c] = lc; S.k++; U.newmap = 1; }
            S.idx = childStart[S.j][S.idx] + lc; S.j++;
            u32 v = PMat(S.j, S.idx);
            if (S.j == NL && v > Nroot) ok = false;
            if (v > Nroot) v = Nroot;
            s += (i64)v - (i64)ub[f]; ub[f] = v;
        }
        oldK[i] = K; asg[i] = c; if (c == K) K++;
        sum = s;
        if (!ok || !(s > frameThr)) return false;
        // Coupled-frame bound at odd labels >= CPL_FROM (when residual just dropped!)
        if (USE_COUPLED && (i & 1) && i >= CPL_FROM && i < 29 && K <= 12) {
            // Choose G = root frame + all frames with <= 2 unplaced pairs (4 unplaced labels),
            // or if none complete yet, root + frames with highest ub and fewest unplaced labels.
            u32 G = (1u << 14);
            int added = 0;
            for (int f = 0; f < 14; f++) {
                int un = 14 - fs[f].j;
                if (un == 0 || (un <= 4 && i >= 21) || (un <= 2)) { G |= (1u << f); added++; }
            }
            if (added > 0) {
                i64 cv = coupledFrames(G, i);
                if (!(cv > F_U)) { cplPrune++; return false; }
            }
        }
        return true;
    }

    void pop(int i) {
        int t = 0;
        for (int f : FL[i]) {
            Und& U = und[i][t++]; FS& S = fs[f];
            if (U.newmap) S.map[asg[i]] = -1;
            S.idx = U.idx; S.k = U.k; S.j = U.j;
            sum += (i64)U.ub - (i64)ub[f]; ub[f] = U.ub;
        }
        K = oldK[i];
    }

    void leaf() {
        leaves++;
        u64 M = exactM(asg, K);
        i64 sl = 82944 - (i64)Nroot;
        for (int f = 0; f < 14; f++) sl += 82944 - (i64)Ntab[fs[f].idx];
        i64 hU = (i64)M * 7 * ((i64)1 << (24 - K));
        if (sl >= 0 && sl < (i64)envMax.size() && hU > envMax[sl]) envMax[sl] = hU;
        if (hU > F_U) {
            highCnt++;
            if (highF) {
                lock_guard<mutex> g(highMu);
                fprintf(highF, "%lld %llu %d", (long long)hU, (unsigned long long)M, K);
                for (int q = 0; q < 30; q++) fprintf(highF, " %d", asg[q]);
                fputc('\n', highF);
            }
        }
    }

    inline int type(int c) const { return c < K0 ? c : K0; }
    bool lexPrune(int i) {
        if (i - 14 > DSYM || !curRoot) return false;
        int nm[32];
        for (size_t e = 0; e < curRoot->hinv.size(); e++) {
            const auto& hi = curRoot->hinv[e]; const auto& sg = curRoot->sigma[e];
            for (int q = 0; q < 32; q++) nm[q] = -1;
            int nn = 0;
            for (int p = 14; p < i; p++) {
                int pre = hi[p - 14]; if (pre >= i) break;
                int blk = asg[pre], v;
                if (blk < K0) v = sg[blk]; else { if (nm[blk] < 0) nm[blk] = K0 + nn++; v = nm[blk]; }
                if (v < asg[p]) { symPruned++; return true; }
                if (v > asg[p]) break;
            }
        }
        return false;
    }

    bool fillPairTable(int e) {
        if (K > PB_MAXK) return false;
        int q = (e - 14) >> 1;
        PairTable& P = pt[q];
        uint16_t vec[PB_MAXK][16]; memset(vec, 0, sizeof(vec[0]) * K);
        for (int l = 0; l < e; l++) {
            uint16_t* dst = vec[asg[l]];
            for (int x = 0; x < 16; x++) dst[x] += GVP[q][l][x];
        }
        P.K = K;
        P.B = pairEval16(K, vec, P.b0, P.b1);
        pbCount(K, P.b0, nullptr, P.D0);
        pbCount(K, P.b1, nullptr, P.D1);
        pbCount(K, P.b0, P.b1, P.TC);
        P.tieOk = false;
        int un1 = 30 - (e + 1), un2 = 30 - (e + 2);
        P.tail1 = (i64)((un1 - 1) / 2) * 88080384LL + 58720256LL;
        P.tail2 = (i64)(un2 / 2) * 88080384LL;
        return true;
    }

    void dfs(int i) {
        if (i == 30) { leaf(); return; }
        int t14 = i > 14 ? type(asg[14]) : 0;
        if (USE_PE && !(i & 1) && i >= PE_FROM) {
            // Even label e >= PE_FROM: fill pair table once, do 2-step lookahead over (c, c2)!
            int q = (i - 14) >> 1;
            if (fillPairTable(i)) {
                PairTable& P = pt[q];
                for (int c = 0; c <= K; c++) {
                    if (SYM && i > 14 && type(c) < t14) continue;
                    // First check pe1
                    if (!(P.pe1(c) > F_U)) { nodes++; pePrune++; continue; }
                    // 2-step pair lookahead: check ALL valid c2 for i+1!
                    int Knext = c == K ? K + 1 : K;
                    int t14_next = i == 14 ? type(c) : t14;
                    u64 mask = 0;
                    for (int c2 = 0; c2 <= Knext; c2++) {
                        if (SYM && type(c2) < t14_next) continue;
                        if (P.pe2(c, c2) > F_U) mask |= (1ull << c2);
                    }
                    if (!mask) { nodes++; pe2Prune++; continue; }
                    validC2[q] = mask;
                    if (push(i, c) && !(SYM && lexPrune(i + 1))) {
                        // Directly iterate only surviving c2 at i + 1!
                        int i2 = i + 1;
                        u64 m = validC2[q];
                        while (m) {
                            int c2 = __builtin_ctzll(m); m &= m - 1;
                            if (push(i2, c2) && !(SYM && lexPrune(i2 + 1))) dfs(i2 + 1);
                            pop(i2);
                        }
                    }
                    pop(i);
                }
                return;
            }
        }
        for (int c = 0; c <= K; c++) {
            if (SYM && i > 14 && type(c) < t14) continue;
            if (push(i, c) && !(SYM && lexPrune(i + 1))) dfs(i + 1);
            pop(i);
        }
    }
};

struct Task { int root; vector<int> pre; };

void runSelfTests() {
    mt19937 rng(20261210);
    // 1. AVX2 evalM16 vs scalar
    long bad1 = 0;
    for (int it = 0; it < 200; it++) {
        int K = 1 + rng() % 10;
        uint16_t vec[16][16];
        for (int k = 0; k < K; k++) for (int x = 0; x < 16; x++) vec[k][x] = rng() % 30;
        if (evalM16_avx2(K, vec) != evalM16_scalar(K, vec)) bad1++;
    }
    // 2. PairTable pe1/pe2 vs directPE4
    long bad2 = 0;
    Worker* W = new Worker();
    for (int it = 0; it < 150; it++) {
        int e = 14 + 2 * (rng() % 8);
        int K0 = 3 + rng() % 6;
        for (int l = 0; l < e; l++) W->asg[l] = rng() % K0;
        // renumber to RGS
        int mp[32]; memset(mp, -1, sizeof mp); int k = 0;
        for (int l = 0; l < e; l++) { if (mp[W->asg[l]] < 0) mp[W->asg[l]] = k++; W->asg[l] = mp[W->asg[l]]; }
        W->K = k;
        assert(W->fillPairTable(e));
        int q = (e - 14) >> 1;
        PairTable& P = W->pt[q];
        for (int c = 0; c <= k; c++) {
            W->asg[e] = c; W->K = c == k ? k + 1 : k;
            if (P.pe1(c) != W->directPE4(e)) bad2++;
            int k2 = W->K;
            for (int c2 = 0; c2 <= k2; c2++) {
                W->asg[e + 1] = c2; W->K = c2 == k2 ? k2 + 1 : k2;
                if (P.pe2(c, c2) != W->directPE4(e + 1)) bad2++;
            }
        }
        W->K = k;
    }
    // 3. Coupled-frame soundness on 50 random complete partitions across all depths
    long bad3 = 0, tested3 = 0;
    for (int it = 0; it < 2000 && tested3 < 50; it++) {
        int K = 4 + rng() % 5;
        int p[30]; for (int l = 0; l < 30; l++) p[l] = rng() % K;
        int mp[32]; memset(mp, -1, sizeof mp); int kk = 0;
        for (int l = 0; l < 30; l++) { if (mp[p[l]] < 0) mp[p[l]] = kk++; p[l] = mp[p[l]]; }
        u64 M = exactM(p, kk);
        i64 trueU = (i64)M * 7 * ((i64)1 << (24 - kk));
        auto frameN = [&](int f) {
            int arr[14];
            if (f == 14) { for (int q = 0; q < 14; q++) arr[q] = p[q]; }
            else { for (int l = 0; l < 30; l++) if (cpos[f][l] >= 0) arr[cpos[f][l]] = p[l]; }
            int m[32]; memset(m, -1, sizeof m); int mk = 0; u32 idx = 0;
            for (int q = 0; q < 14; q++) { if (m[arr[q]] < 0) m[arr[q]] = mk++; idx = childStart[q][idx] + m[arr[q]]; }
            return Ntab[idx];
        };
        u32 maxN = 0;
        for (int f = 0; f < 15; f++) maxN = max(maxN, frameN(f));
        if (frameN(14) != maxN) continue;
        tested3++;
        Root R; R.N = frameN(14); R.rgs.assign(p, p + 14);
        W->initRoot(R);
        for (int i = 14; i < 30; i++) {
            W->asg[i] = p[i];
            int c = p[i];
            for (int f : FL[i]) {
                auto& S = W->fs[f];
                int lc = S.map[c]; if (lc < 0) { lc = S.k; S.map[c] = lc; S.k++; }
                S.idx = childStart[S.j][S.idx] + lc; S.j++;
                W->ub[f] = min(PMat(S.j, S.idx), W->Nroot);
            }
            if (c >= W->K) W->K = c + 1;
            if (W->directPE4(i) < trueU) bad3++;
            u32 G = (1u << 14) | (rng() & 0x3FFF);
            if (W->coupledFrames(G, i) < trueU) bad3++;
        }
    }
    delete W;
    printf("selftest: evalM16_avx2 bad=%ld, pairTable bad=%ld, coupled/PE soundness bad=%ld (tested %ld full partitions)\n", bad1, bad2, bad3, tested3);
    if (bad1 || bad2 || bad3) { fprintf(stderr, "SELFTEST FAILED!\n"); exit(9); }
}

int main(int argc, char** argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: bb4_fast datadir F_M rootsfile outprefix [D] [tLo tHi]\n");
        fprintf(stderr, "  Enumerates ALL d=4 partitions with H4 > F_M/13440 (exact).\n");
        return 1;
    }
    string dir = argv[1];
    int F_M = atoi(argv[2]); // e.g., 4756 (for L=104), 4752 (L=108), 4750 (L=110), 4748 (L=112)
    string rf = argv[3];
    string outp = argv[4];
    int D = argc > 5 ? atoi(argv[5]) : 4;
    long tLo = argc > 7 ? atol(argv[6]) : 0;
    long tHi = argc > 7 ? atol(argv[7]) : LONG_MAX;
    if (getenv("DSYM")) DSYM = atoi(getenv("DSYM"));
    if (getenv("NOPE")) USE_PE = false;
    if (getenv("NOCPL")) USE_COUPLED = false;
    if (getenv("PEFROM")) PE_FROM = atoi(getenv("PEFROM"));
    if (getenv("CPLFROM")) CPL_FROM = atoi(getenv("CPLFROM"));

    int L = 4860 - F_M;
    F_U = (i64)F_M << 18;
    frameThr = (i64)256 * F_M; // since 1024 * frameThr = 262144 * F_M = F_U

    buildLevels();
    buildFrames();
    Ntab = (u32*)malloc(4 * C[NL]);
    PMall = (u32*)malloc(4 * PMoff[NL]);
    { FILE* f = fopen((dir + "/Ntab.bin").c_str(), "rb"); if (fread(Ntab, 4, C[NL], f) != C[NL]) return 2; fclose(f); }
    { FILE* f = fopen((dir + "/PM.bin").c_str(), "rb"); if (fread(PMall, 4, PMoff[NL], f) != PMoff[NL]) return 2; fclose(f); }

    runSelfTests();

    // Load roots: need every d=3 orbit with 15 * N > 256 * F_M  <=>  15*(82944 - N) < 256*L
    {
        FILE* f = fopen(rf.c_str(), "r"); u32 N; int sz;
        while (fscanf(f, "%u %d", &N, &sz) == 2) {
            Root R; R.N = N; R.rgs.resize(14);
            for (int i = 0; i < 14; i++) if (fscanf(f, "%d", &R.rgs[i]) != 1) return 3;
            if ((i64)15 * (i64)N > frameThr) {
                if (SYM && DSYM > 0) buildRootSym(R);
                roots.push_back(R);
            }
        }
        fclose(f);
    }
    // Verify root list covers ALL required d=3 score levels in hist.txt!
    {
        FILE* f = fopen((dir + "/hist.txt").c_str(), "r"); u32 N; unsigned long long cnt;
        set<u32> need, have;
        while (fscanf(f, "%u %llu", &N, &cnt) == 2) if ((i64)15 * (i64)N > frameThr) need.insert(N);
        fclose(f);
        for (auto& R : roots) have.insert(R.N);
        if (need != have) {
            fprintf(stderr, "ERROR: root list does not cover all needed d=3 levels!\n");
            return 4;
        }
        printf("F_M=%d/13440 (L=%d) frameThr=%lld roots=%zu levels:", F_M, L, (long long)frameThr, roots.size());
        for (u32 n : need) printf(" %.2f/896", n / 256.0);
        printf("\n");
    }

    // Generate tasks at depth D
    vector<Task> tasks;
    {
        Worker* W = new Worker();
        for (int r = 0; r < (int)roots.size(); r++) {
            if (!W->initRoot(roots[r])) continue;
            vector<int> pre;
            function<void(int)> gen = [&](int i) {
                if (i == 14 + D) { tasks.push_back({r, pre}); return; }
                int t14 = i > 14 ? W->type(W->asg[14]) : 0;
                for (int c = 0; c <= W->K; c++) {
                    if (SYM && i > 14 && W->type(c) < t14) continue;
                    if (W->push(i, c) && !(SYM && W->lexPrune(i + 1))) {
                        pre.push_back(c); gen(i + 1); pre.pop_back();
                    }
                    W->pop(i);
                }
            };
            gen(14);
        }
        delete W;
    }
    printf("total tasks=%zu (PE=%d from %d, CPL=%d from %d, DSYM=%d)\n",
           tasks.size(), USE_PE, PE_FROM, USE_COUPLED, CPL_FROM, DSYM);
    if (tHi > (long)tasks.size()) tHi = tasks.size();
    if (tLo > 0 || tHi < (long)tasks.size()) {
        tasks = vector<Task>(tasks.begin() + tLo, tasks.begin() + tHi);
        printf("CHUNK tasks [%ld,%ld) (%zu tasks)\n", tLo, tHi, tasks.size());
    }
    fflush(stdout);

    highF = fopen((outp + "_high.txt").c_str(), "w");
    int nth = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : (int)max(1u, thread::hardware_concurrency());
    vector<Worker*> ws(nth);
    atomic<int> next(0), done(0);
    auto t0 = chrono::steady_clock::now();
    vector<thread> th;
    for (int t = 0; t < nth; t++) {
        ws[t] = new Worker();
        th.emplace_back([&, t]() {
            Worker& W = *ws[t];
            for (;;) {
                int k = next++;
                if (k >= (int)tasks.size()) break;
                Task& T = tasks[k];
                W.initRoot(roots[T.root]);
                bool alive = true; int i = 14;
                for (; i < 14 + (int)T.pre.size(); i++) {
                    if (!W.push(i, T.pre[i - 14])) { alive = false; i++; break; }
                }
                if (alive) W.dfs(i);
                for (int j = i - 1; j >= 14; j--) W.pop(j);
                int d = ++done;
                if (d % 5000 == 0 || d == (int)tasks.size()) {
                    double s = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                    fprintf(stderr, "[%.1fs] tasks %d/%zu\n", s, d, tasks.size());
                }
            }
        });
    }
    for (auto& x : th) x.join();
    double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    u64 nodes = 0, leaves = 0, highCnt = 0, peP = 0, pe2P = 0, cplP = 0, symP = 0;
    vector<i64> env(256 * 200, -1);
    for (auto w : ws) {
        nodes += w->nodes; leaves += w->leaves; highCnt += w->highCnt;
        peP += w->pePrune; pe2P += w->pe2Prune; cplP += w->cplPrune; symP += w->symPruned;
        for (size_t i = 0; i < env.size(); i++) env[i] = max(env[i], w->envMax[i]);
    }
    fclose(highF);
    FILE* g = fopen((outp + "_env.txt").c_str(), "w");
    for (size_t i = 0; i < env.size(); i++) if (env[i] >= 0) fprintf(g, "%zu %lld\n", i, (long long)env[i]);
    fclose(g);

    printf("done in %.2fs (%d threads): nodes=%llu leaves=%llu high(>F_M)=%llu\n",
           secs, nth, (unsigned long long)nodes, (unsigned long long)leaves, (unsigned long long)highCnt);
    printf("prunes: pe1=%llu pe2_lookahead=%llu coupled=%llu lex=%llu\n",
           (unsigned long long)peP, (unsigned long long)pe2P, (unsigned long long)cplP, (unsigned long long)symP);
    return 0;
}
