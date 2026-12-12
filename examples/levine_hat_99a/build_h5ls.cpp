// Expands d=4 orbits (hU > floorU) under G4 = AGL(4,2) x swap in parallel,
// sorts all keys in-place using bottom 8 bits for level index, checks uniqueness & orbit sizes,
// and writes compact instant-load H5LS binary:
//   magic "H5LS" (4B), uint32 nlev, uint64 nk, int64 capVal[nlev+1], u128 allKeys[nk], uint8 keyLev[nk].
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128;
static inline int par(int v) { return __builtin_popcount(v) & 1; }

struct Orb { i64 hU; int sz; uint8_t lev; array<uint8_t, 30> asg; };

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: build_h5ls out.h5ls floorM\n"); return 1; }
    string outPath = argv[1];
    int floorM = atoi(argv[2]);
    i64 floorU = (i64)floorM << 18;

    vector<array<uint8_t, 30>> G;
    G.reserve(645120);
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
    map<i64, int, greater<i64>> valToLev;
    string line;
    u64 expectedTotal = 0;
    while (getline(cin, line)) {
        if (line.empty()) continue;
        istringstream is(line);
        Orb o; u64 M; int K;
        if (!(is >> o.hU >> M >> K >> o.sz)) continue;
        for (int i = 0; i < 30; i++) { int x; is >> x; o.asg[i] = (uint8_t)x; }
        if (o.hU > floorU) {
            valToLev[o.hU] = 0;
            expectedTotal += o.sz;
            orbs.push_back(o);
        }
    }
    vector<i64> capVal;
    int lv = 0;
    for (auto& [v, id] : valToLev) { id = lv++; capVal.push_back(v); }
    capVal.push_back(floorU);
    if (lv > 250) { fprintf(stderr, "too many levels (%d > 250)\n", lv); return 3; }
    for (auto& o : orbs) o.lev = (uint8_t)valToLev[o.hU];
    fprintf(stderr, "expanding %zu orbits (%d levels) -> expected %llu keys (%.2f GB)\n",
            orbs.size(), lv, (unsigned long long)expectedTotal, expectedTotal * 17.0 / (1024.0 * 1024.0 * 1024.0));

    vector<size_t> offs(orbs.size() + 1, 0);
    for (size_t i = 0; i < orbs.size(); i++) offs[i + 1] = offs[i] + (size_t)orbs[i].sz;
    vector<u128> allKeys(expectedTotal);

    int nth = getenv("NTHREADS") ? atoi(getenv("NTHREADS")) : (int)max(1u, thread::hardware_concurrency());
    atomic<size_t> next(0);
    atomic<int> err(0);
    vector<thread> th;
    for (int t = 0; t < nth; t++) {
        th.emplace_back([&]() {
            vector<u128> keys; keys.reserve(G.size());
            for (;;) {
                size_t idx = next++;
                if (idx >= orbs.size()) break;
                const Orb& o = orbs[idx];
                keys.clear();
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
                    keys.push_back((key << 8) | (u128)o.lev);
                }
                sort(keys.begin(), keys.end());
                keys.erase(unique(keys.begin(), keys.end()), keys.end());
                if ((int)keys.size() != o.sz) {
                    fprintf(stderr, "orbit %zu size mismatch: %zu vs %d\n", idx, keys.size(), o.sz);
                    err = 2; return;
                }
                memcpy(allKeys.data() + offs[idx], keys.data(), keys.size() * 16);
            }
        });
    }
    for (auto& x : th) x.join();
    if (err) return err.load();

    // Parallel radix/bucket sort by top 8 bits (256 buckets, Wait: top nibble is always 0 since RGS[0]==0,
    // second nibble is 0 or 1, third nibble is 0..2, fourth nibble is 0..3 -> top 20 bits gives many buckets!).
    // Even simpler: std::sort or 256-bucket parallel sort on bits 112..120 (nibbles 1,2)!
    // Better: sort 64 chunks in parallel and multiway merge, or simply sort chunks by top 16 bits of key (nibbles 0..3)!
    // Wait: nibbles 0..3 have values: n0=0, n1 in {0,1}, n2 in {0,1,2}, n3 in {0..3} -> 15 distinct prefixes!
    // Nibbles 0..5 -> 203 distinct prefixes (Bell(6)=203)! Bucket by nibbles 1..5 (20 bits -> hash/array)!
    // Let's use 256 buckets by (key >> 108) & 0xFF (nibbles 3 and 4? No, nibbles 2..4!).
    // Wait: top bits of key are bits 127..8 (nibble 0 = bits 127..124, nibble 1 = 123..120, nibble 2 = 119..116, nibble 3 = 115..112).
    // Even cleaner: bucket by (uint32_t)(key >> 104) (nibbles 0..5 = top 24 bits, max value < 0x023456, Wait: nibble0=0, nibble1<=1, nibble2<=2, nibble3<=3, nibble4<=4, nibble5<=5).
    // Bucket ID = (((n1*3 + n2)*4 + n3)*5 + n4)*6 + n5 -> 0..719! (720 buckets, sorted in order!)
    auto bucketOf = [](u128 k) -> int {
        int n1 = (int)((k >> 120) & 15);
        int n2 = (int)((k >> 116) & 15);
        int n3 = (int)((k >> 112) & 15);
        int n4 = (int)((k >> 108) & 15);
        int n5 = (int)((k >> 104) & 15);
        return (((n1 * 3 + n2) * 4 + n3) * 5 + n4) * 6 + n5;
    };
    const int NB = 720;
    vector<size_t> bcnt(NB, 0);
    for (size_t i = 0; i < expectedTotal; i++) bcnt[bucketOf(allKeys[i])]++;
    vector<size_t> boff(NB + 1, 0);
    for (int b = 0; b < NB; b++) boff[b + 1] = boff[b] + bcnt[b];
    vector<u128> sorted(expectedTotal);
    vector<size_t> bcur = boff;
    for (size_t i = 0; i < expectedTotal; i++) {
        int b = bucketOf(allKeys[i]);
        sorted[bcur[b]++] = allKeys[i];
    }
    allKeys.clear(); allKeys.shrink_to_fit();

    // Sort each bucket in parallel!
    atomic<int> bnext(0);
    th.clear();
    for (int t = 0; t < nth; t++) {
        th.emplace_back([&]() {
            for (;;) {
                int b = bnext++;
                if (b >= NB) break;
                if (boff[b + 1] > boff[b]) sort(sorted.begin() + boff[b], sorted.begin() + boff[b + 1]);
            }
        });
    }
    for (auto& x : th) x.join();

    // Unpack keyLev and verify strict ascending keys (no duplicates!)
    vector<uint8_t> keyLev(expectedTotal);
    for (size_t i = 0; i < expectedTotal; i++) {
        keyLev[i] = (uint8_t)(sorted[i] & 0xFF);
        sorted[i] &= ~(u128)0xFF;
        if (i && sorted[i] <= sorted[i - 1]) {
            fprintf(stderr, "ERROR: sort order or duplicate key at i=%zu!\n", i);
            return 4;
        }
    }

    FILE* out = fopen(outPath.c_str(), "wb");
    if (!out) { fprintf(stderr, "cannot open %s\n", outPath.c_str()); return 5; }
    fwrite("H5LS", 1, 4, out);
    uint32_t nl = (uint32_t)lv;
    uint64_t nk = (uint64_t)expectedTotal;
    fwrite(&nl, 4, 1, out);
    fwrite(&nk, 8, 1, out);
    fwrite(capVal.data(), 8, nl + 1, out);
    fwrite(sorted.data(), 16, nk, out);
    fwrite(keyLev.data(), 1, nk, out);
    fclose(out);
    fprintf(stderr, "wrote %s: %u levels, %llu keys\n", outPath.c_str(), nl, (unsigned long long)nk);
    return 0;
}
