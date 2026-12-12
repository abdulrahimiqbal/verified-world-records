// Parallelized exact d=4 orbit classifier under G4 = AGL(4,2) x swap (order 645120).
// Input lines: "hU M K asg0 ... asg29"
// Output lines: "hU M K orbitSize rgs0 ... rgs29" sorted by hU desc.
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64; typedef int64_t i64;
static inline int par(int v) { return __builtin_popcount(v) & 1; }

struct Rec { i64 hU; u64 M; int K; array<uint8_t, 30> asg; };

int main() {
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
    fprintf(stderr, "group order %zu\n", G.size());

    vector<Rec> recs;
    string line;
    while (getline(cin, line)) {
        if (line.empty()) continue;
        istringstream is(line);
        Rec r; unsigned long long mtmp;
        if (!(is >> r.hU >> mtmp >> r.K)) continue;
        r.M = mtmp;
        for (int i = 0; i < 30; i++) { int x; is >> x; r.asg[i] = (uint8_t)x; }
        recs.push_back(r);
    }
    fprintf(stderr, "read %zu input partitions\n", recs.size());

    int nth = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : (int)max(1u, thread::hardware_concurrency());
    vector<map<array<uint8_t, 30>, tuple<i64, u64, int, int>>> loc(nth);
    atomic<size_t> next(0);
    vector<thread> th;
    for (int t = 0; t < nth; t++) {
        th.emplace_back([&, t]() {
            auto& mp_out = loc[t];
            for (;;) {
                size_t idx = next++;
                if (idx >= recs.size()) break;
                const Rec& r = recs[idx];
                array<uint8_t, 30> best; best.fill(255);
                int cnt = 0;
                for (const auto& p : G) {
                    uint8_t arr[30];
                    for (int i = 0; i < 30; i++) arr[p[i]] = r.asg[i];
                    int8_t mp[32]; memset(mp, -1, sizeof mp);
                    int k = 0, cmp = 0;
                    array<uint8_t, 30> img;
                    for (int i = 0; i < 30; i++) {
                        int v = mp[arr[i]];
                        if (v < 0) { v = k++; mp[arr[i]] = (int8_t)v; }
                        img[i] = (uint8_t)v;
                        if (cmp == 0) {
                            if (img[i] < best[i]) cmp = -1;
                            else if (img[i] > best[i]) { cmp = 1; break; }
                        }
                    }
                    if (cmp < 0) { best = img; cnt = 1; }
                    else if (cmp == 0) cnt++;
                }
                if (!mp_out.count(best)) mp_out[best] = {r.hU, r.M, r.K, (int)(G.size() / cnt)};
            }
        });
    }
    for (auto& x : th) x.join();

    map<array<uint8_t, 30>, tuple<i64, u64, int, int>> reps;
    for (int t = 0; t < nth; t++) {
        for (auto& [k, v] : loc[t]) {
            auto it = reps.find(k);
            if (it == reps.end()) reps[k] = v;
            else if (get<0>(it->second) != get<0>(v)) {
                fprintf(stderr, "ERROR: H4 mismatch inside orbit!\n"); return 2;
            }
        }
    }

    map<i64, pair<int, u64>> byVal;
    for (auto& [k, v] : reps) {
        byVal[get<0>(v)].first++;
        byVal[get<0>(v)].second += get<3>(v);
    }
    u64 totLab = 0;
    fprintf(stderr, "%zu input partitions -> %zu orbits\n", recs.size(), reps.size());
    for (auto it = byVal.rbegin(); it != byVal.rend(); ++it) {
        totLab += it->second.second;
        fprintf(stderr, "  hU=%lld (%.4f/13440 = %.9f): %d orbits, %llu labelled (cum %llu)\n",
                (long long)it->first, it->first / 262144.0, it->first / (13440.0 * 262144.0),
                it->second.first, (unsigned long long)it->second.second, (unsigned long long)totLab);
    }

    vector<pair<i64, array<uint8_t, 30>>> out;
    out.reserve(reps.size());
    for (auto& [k, v] : reps) out.push_back({get<0>(v), k});
    sort(out.begin(), out.end(), [](auto& a, auto& b) {
        return a.first != b.first ? a.first > b.first : a.second < b.second;
    });
    for (auto& [hU, k] : out) {
        auto [u, M, K, sz] = reps[k];
        printf("%lld %llu %d %d", (long long)u, (unsigned long long)M, K, sz);
        for (int i = 0; i < 30; i++) printf(" %d", k[i]);
        printf("\n");
    }
    return 0;
}
