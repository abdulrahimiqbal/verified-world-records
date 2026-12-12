// Parallelized d=4 orbit expander under G4 = AGL(4,2) x swap (order 645120).
// Input lines: "hU M K orbitSize rgs0 ... rgs29"
// Output (binary): for each orbit, int64 hU (8 bytes), uint8 rep[30], uint64 n, then n sorted u128 keys.
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128;
static inline int par(int v) { return __builtin_popcount(v) & 1; }

struct Orb { i64 hU; int sz; array<uint8_t, 30> asg; };

int main(int argc, char** argv) {
    if (argc < 2) { fprintf(stderr, "usage: expand4_par out.bin [min_hU]\n"); return 1; }
    i64 min_hU = argc > 2 ? atoll(argv[2]) : 0;

    vector<array<uint8_t, 30>> G;
    G.reserve(645120);
    for (int u1 = 1; u1 < 16; u1++)
    for (int u2 = 1; u2 < 16; u2++) if (u2 != u1)
    for (int u3 = 1; u3 < 16; u3++) {
        int s12 = u1 ^ u2;
        if (u3 == u1 || u3 == u2 || u3 == s12) continue;
        int span3 = (1 << 0) | (1 << u1) | (1 << u2) | (1 << s12) |
                    (1 << u3) | (1 << (u3 ^ u1)) | (1 << (u3 ^ u2)) | (1 << (u3 ^ s12));
        for (int u4 = 1; u4 < 16; u4++) {
            if ((span3 >> u4) & 1) continue;
            int us[4] = {u1, u2, u3, u4};
            int Ma[16]; Ma[0] = 0;
            for (int a = 1; a < 16; a++) Ma[a] = Ma[a & (a - 1)] ^ us[__builtin_ctz(a)];
            for (int c = 0; c < 16; c++)
            for (int s = 0; s < 2; s++) {
                array<uint8_t, 30> p;
                for (int i = 0; i < 30; i++) {
                    int a = i / 2 + 1, b = i % 2;
                    p[i] = 2 * (Ma[a] - 1) + (b ^ par(a & c) ^ s);
                }
                G.push_back(p);
            }
        }
    }

    vector<Orb> orbs;
    string line;
    while (getline(cin, line)) {
        if (line.empty()) continue;
        istringstream is(line);
        Orb o; u64 M; int K;
        if (!(is >> o.hU >> M >> K >> o.sz)) continue;
        for (int i = 0; i < 30; i++) { int x; is >> x; o.asg[i] = (uint8_t)x; }
        if (o.hU > min_hU) orbs.push_back(o);
    }

    int nth = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : (int)max(1u, thread::hardware_concurrency());
    vector<vector<u128>> results(orbs.size());
    atomic<size_t> next(0);
    atomic<int> err(0);
    vector<thread> th;
    for (int t = 0; t < nth; t++) {
        th.emplace_back([&]() {
            for (;;) {
                size_t idx = next++;
                if (idx >= orbs.size()) break;
                const Orb& o = orbs[idx];
                vector<u128> keys; keys.reserve(G.size());
                for (const auto& p : G) {
                    uint8_t arr[30];
                    for (int i = 0; i < 30; i++) arr[p[i]] = o.asg[i];
                    int8_t mp[32]; memset(mp, -1, sizeof mp);
                    int k = 0; u128 key = 0;
                    for (int i = 0; i < 30; i++) {
                        int v = mp[arr[i]];
                        if (v < 0) { v = k++; mp[arr[i]] = (int8_t)v; }
                        if (v > 15) { err = 1; return; }
                        key = (key << 4) | (u128)v;
                    }
                    keys.push_back(key << 8);
                }
                sort(keys.begin(), keys.end());
                keys.erase(unique(keys.begin(), keys.end()), keys.end());
                if ((int)keys.size() != o.sz) {
                    fprintf(stderr, "orbit %zu size mismatch: %zu vs %d\n", idx, keys.size(), o.sz);
                    err = 2; return;
                }
                results[idx] = std::move(keys);
            }
        });
    }
    for (auto& x : th) x.join();
    if (err) return err.load();

    FILE* out = fopen(argv[1], "wb");
    u64 total = 0;
    for (size_t idx = 0; idx < orbs.size(); idx++) {
        const Orb& o = orbs[idx];
        uint64_t n = results[idx].size();
        fwrite(&o.hU, 8, 1, out);
        fwrite(o.asg.data(), 1, 30, out);
        fwrite(&n, 8, 1, out);
        fwrite(results[idx].data(), 16, n, out);
        total += n;
    }
    fclose(out);
    fprintf(stderr, "expanded %zu orbits -> %llu labelled partitions (%.1f MB)\n",
            orbs.size(), (unsigned long long)total, total * 16.0 / (1024.0 * 1024.0));
    return 0;
}
