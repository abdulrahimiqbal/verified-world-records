// Parallelized d=3 orbit classifier under G3 = AGL(3,2) x swap (order 2688).
// Identical mathematical specification to rootclass.cpp, multithreaded + exact invariance check.
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64; typedef uint32_t u32;
const int NL = 14;
u64 C[NL + 1];
vector<u32> childStart[NL];
vector<uint8_t> kval[NL];

void build() {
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
}
inline u32 rankRGS(const int* r) {
    u32 idx = 0;
    for (int j = 0; j < NL; j++) idx = childStart[j][idx] + r[j];
    return idx;
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: rootclass_par dir Nmin\n"); return 1; }
    string dir = argv[1]; u32 Nmin = atoi(argv[2]);
    build();
    vector<u32> Ntab(C[NL]);
    {
        FILE* f = fopen((dir + "/Ntab.bin").c_str(), "rb");
        size_t got = fread(Ntab.data(), 4, C[NL], f);
        fclose(f);
        if (got != C[NL]) { fprintf(stderr, "short read\n"); return 1; }
    }
    vector<array<int, NL>> G;
    for (int u1 = 1; u1 < 8; u1++)
    for (int u2 = 1; u2 < 8; u2++) if (u2 != u1)
    for (int u3 = 1; u3 < 8; u3++) {
        if (u3 == u1 || u3 == u2 || u3 == (u1 ^ u2)) continue;
        for (int c = 0; c < 8; c++)
        for (int s = 0; s < 2; s++) {
            array<int, NL> p;
            for (int i = 0; i < NL; i++) {
                int a = i / 2 + 1, b = i % 2;
                int Aa = ((a & 1) ? u1 : 0) ^ ((a & 2) ? u2 : 0) ^ ((a & 4) ? u3 : 0);
                int nb = b ^ (__builtin_popcount(a & c) & 1) ^ s;
                p[i] = 2 * (Aa - 1) + nb;
            }
            G.push_back(p);
        }
    }
    fprintf(stderr, "group size %zu\n", G.size());

    FILE* f = fopen((dir + "/top.bin").c_str(), "rb");
    vector<array<uint8_t, 18>> recs; array<uint8_t, 18> r;
    while (fread(r.data(), 1, 18, f) == 18) {
        u32 idx; memcpy(&idx, r.data(), 4);
        if (Ntab[idx] >= Nmin) recs.push_back(r);
    }
    fclose(f);
    fprintf(stderr, "filtered %zu records >= %u\n", recs.size(), Nmin);

    int nth = max(1u, thread::hardware_concurrency());
    vector<unordered_map<u64, pair<int, u32>>> local_orbs(nth);
    vector<map<u32, u64>> local_lcnt(nth);
    vector<long> local_bad(nth, 0), local_rmis(nth, 0);
    atomic<size_t> next(0);
    vector<thread> th;
    for (int t = 0; t < nth; t++) {
        th.emplace_back([&, t]() {
            auto& orbs = local_orbs[t];
            auto& lcnt = local_lcnt[t];
            long bad = 0, rmis = 0;
            const size_t CH = 256;
            for (;;) {
                size_t lo = next.fetch_add(CH);
                if (lo >= recs.size()) break;
                size_t hi = min(recs.size(), lo + CH);
                for (size_t ri = lo; ri < hi; ri++) {
                    const auto& rec = recs[ri];
                    u32 idx; memcpy(&idx, rec.data(), 4);
                    u32 N = Ntab[idx];
                    lcnt[N]++;
                    int rg[NL]; for (int i = 0; i < NL; i++) rg[i] = rec[4 + i];
                    if (rankRGS(rg) != idx) { rmis++; continue; }
                    u64 best = ~0ull; int stab = 0;
                    for (const auto& p : G) {
                        int arr[NL]; for (int i = 0; i < NL; i++) arr[p[i]] = rg[i];
                        int mp[NL]; memset(mp, -1, sizeof mp); int k = 0; u64 key = 0; int out[NL];
                        for (int i = 0; i < NL; i++) {
                            if (mp[arr[i]] < 0) mp[arr[i]] = k++;
                            out[i] = mp[arr[i]];
                            key = (key << 4) | (u64)out[i];
                        }
                        if (Ntab[rankRGS(out)] != N) bad++;
                        if (key < best) { best = key; stab = 1; }
                        else if (key == best) stab++;
                    }
                    if (!orbs.count(best)) orbs[best] = {(int)(G.size() / stab), N};
                }
            }
            local_bad[t] = bad;
            local_rmis[t] = rmis;
        });
    }
    for (auto& x : th) x.join();

    long bad = 0, rmis = 0;
    map<u64, pair<int, u32>> orbits;
    map<u32, u64> levelCount;
    for (int t = 0; t < nth; t++) {
        bad += local_bad[t]; rmis += local_rmis[t];
        for (auto& [k, v] : local_orbs[t]) if (!orbits.count(k)) orbits[k] = v;
        for (auto& [k, v] : local_lcnt[t]) levelCount[k] += v;
    }
    if (rmis) { fprintf(stderr, "rank mismatches: %ld\n", rmis); return 1; }
    fprintf(stderr, "invariance violations: %ld\n", bad);
    if (bad) return 2;

    map<u32, pair<int, u64>> perLevel;
    for (auto& [key, v] : orbits) { perLevel[v.second].first++; perLevel[v.second].second += v.first; }
    for (auto& [N, v] : perLevel) {
        fprintf(stderr, "N=%u (%.3f/896): patterns %llu, orbits %d, sum of orbit sizes %llu\n",
                N, N / 256.0, (unsigned long long)levelCount[N], v.first, (unsigned long long)v.second);
        if (levelCount[N] != v.second) { fprintf(stderr, "ORBIT SUM MISMATCH at N=%u!\n", N); return 3; }
    }
    vector<pair<u32, u64>> reps;
    for (auto& [key, v] : orbits) reps.push_back({v.second, key});
    sort(reps.begin(), reps.end(), [](auto& a, auto& b) {
        return a.first != b.first ? a.first > b.first : a.second < b.second;
    });
    for (auto& [N, key] : reps) {
        printf("%u %d", N, orbits[key].first);
        for (int i = NL - 1; i >= 0; i--) printf(" %d", (int)((key >> (4 * i)) & 15));
        printf("\n");
    }
    return 0;
}
