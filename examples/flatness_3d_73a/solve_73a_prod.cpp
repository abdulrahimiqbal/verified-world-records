#include "classes_15_poly.h"
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <mutex>
#include <numeric>
#include <string>
#include <thread>
#include <vector>

using i128 = __int128_t;

static inline i128 iabs128(i128 x) { return x < 0 ? -x : x; }

static inline void cross128(const Vec3i &a, const Vec3i &b, i128 &cx, i128 &cy, i128 &cz) {
  cx = (i128)a.y * b.z - (i128)a.z * b.y;
  cy = (i128)a.z * b.x - (i128)a.x * b.z;
  cz = (i128)a.x * b.y - (i128)a.y * b.x;
}

static inline i128 dot128(const Vec3i &a, i128 bx, i128 by, i128 bz) {
  return (i128)a.x * bx + (i128)a.y * by + (i128)a.z * bz;
}

static inline int64_t dot64(const Vec3i &a, const Vec3i &b) {
  return a.x * b.x + a.y * b.y + a.z * b.z;
}

static bool check_width_poly_exact(
    const PolyI &A, const PolyI &B, const PolyI &C,
    int64_t D0, int64_t Wp, int64_t Wq,
    const Vec3i &u, int s) {
  if (A.sh > 30 || B.sh > 30 || C.sh > 30) return false;
  const i128 scaleA = (i128)1 << A.sh;
  const i128 scaleB = (i128)1 << B.sh;
  const i128 scaleC = (i128)1 << C.sh;
  const i128 multL = (i128)2 * Wq * D0;
  const i128 Wp128 = (i128)Wp;
  for (int i = 0; i < A.nv; ++i) {
    const Vec3i &n0 = A.v[i];
    for (int j = 0; j < B.nv; ++j) {
      const Vec3i &n1 = B.v[j];
      i128 c2x, c2y, c2z;
      cross128(n0, n1, c2x, c2y, c2z);
      i128 u2 = iabs128(dot128(u, c2x, c2y, c2z)) * scaleC;
      for (int k = 0; k < C.nv; ++k) {
        const Vec3i &n2 = C.v[k];
        i128 det = dot128(n2, c2x, c2y, c2z);
        i128 sdet = (s > 0) ? det : -det;
        if (sdet <= 0) return false;
        i128 c0x, c0y, c0z, c1x, c1y, c1z;
        cross128(n1, n2, c0x, c0y, c0z);
        cross128(n2, n0, c1x, c1y, c1z);
        i128 u0 = iabs128(dot128(u, c0x, c0y, c0z)) * scaleA;
        i128 u1 = iabs128(dot128(u, c1x, c1y, c1z)) * scaleB;
        if (multL * (u0 + u1 + u2) > Wp128 * sdet) return false;
      }
    }
  }
  return true;
}

static bool check_minkowski_k3_exact(const PolyI &A, const PolyI &B, const PolyI &C, int64_t D0) {
  if (A.sh > 30 || B.sh > 30 || C.sh > 30) return false;
  i128 thresh = (i128)D0 * D0 * D0 * ((i128)1 << (A.sh + B.sh + C.sh));
  for (int i = 0; i < A.nv; ++i) {
    for (int j = 0; j < B.nv; ++j) {
      i128 c2x, c2y, c2z;
      cross128(A.v[i], B.v[j], c2x, c2y, c2z);
      for (int k = 0; k < C.nv; ++k) {
        i128 det = dot128(C.v[k], c2x, c2y, c2z);
        if (iabs128(det) >= thresh) return false;
      }
    }
  }
  return true;
}

static bool check_sym_psi_exact(
    const ClassDefPoly &cd, const PolyI &P0, const PolyI &Pj,
    int j, uint8_t sig_mask) {
  int j0 = cd.sym_face;
  if (j == j0 || !(cd.orb_mask & (1u << j))) return false;
  if (P0.sh > 30 || Pj.sh > 30) return false;
  i128 M0 = 0;
  for (int vi = 0; vi < P0.nv; ++vi) {
    i128 s = 0;
    for (int l = 0; l < cd.k; ++l) {
      if (l == j0) continue;
      s += iabs128((i128)P0.v[vi].x * cd.S[l].x + (i128)P0.v[vi].y * cd.S[l].y + (i128)P0.v[vi].z * cd.S[l].z);
    }
    if (s > M0) M0 = s;
  }
  int64_t zx = 0, zy = 0, zz = 0;
  for (int i = 0; i < cd.k; ++i) {
    if (i == j) continue;
    int64_t sg = (sig_mask & (1u << i)) ? 1 : -1;
    zx += sg * cd.S[i].x;
    zy += sg * cd.S[i].y;
    zz += sg * cd.S[i].z;
  }
  i128 rhs = M0 * ((i128)1 << Pj.sh);
  i128 sh0 = (i128)1 << P0.sh;
  for (int vi = 0; vi < Pj.nv; ++vi) {
    i128 val = ((i128)Pj.v[vi].x * zx + (i128)Pj.v[vi].y * zy + (i128)Pj.v[vi].z * zz) * sh0;
    if (val <= rhs) return false;
  }
  return true;
}

static std::vector<Vec3i> make_U(int R) {
  std::vector<Vec3i> U;
  auto push_if = [&](int x, int y, int z) {
    if (x == 0 && y == 0 && z == 0) return;
    int g = std::gcd(std::gcd(std::abs(x), std::abs(y)), std::abs(z));
    if (g != 1) return;
    if (x < 0 || (x == 0 && y < 0) || (x == 0 && y == 0 && z < 0)) return;
    U.push_back({x, y, z});
  };
  for (int x = -1; x <= 1; ++x)
    for (int y = -1; y <= 1; ++y)
      for (int z = -1; z <= 1; ++z)
        push_if(x, y, z);
  if (R >= 2) {
    for (int x = -R; x <= R; ++x)
      for (int y = -R; y <= R; ++y)
        for (int z = -R; z <= R; ++z)
          if (std::max({std::abs(x), std::abs(y), std::abs(z)}) > 1)
            push_if(x, y, z);
  }
  return U;
}

static std::vector<Vec3i> make_Z_adm(const ClassDefPoly &cd, int R) {
  std::vector<Vec3i> Z;
  auto push_if = [&](int x, int y, int z) {
    if (x == 0 && y == 0 && z == 0) return;
    if (x < 0 || (x == 0 && y < 0) || (x == 0 && y == 0 && z < 0)) return;
    for (const auto &s : cd.S) {
      if ((s.x == x && s.y == y && s.z == z) || (s.x == -x && s.y == -y && s.z == -z)) return;
    }
    Z.push_back({x, y, z});
  };
  for (int rad = 1; rad <= R; ++rad) {
    for (int x = -rad; x <= rad; ++x)
      for (int y = -rad; y <= rad; ++y)
        for (int z = -rad; z <= rad; ++z)
          if (std::max({std::abs(x), std::abs(y), std::abs(z)}) == rad)
            push_if(x, y, z);
  }
  return Z;
}

static inline void poly_mid_double(const PolyI &P, double invD0, double m[3]) {
  double s = std::ldexp(invD0, -(int)P.sh) / (double)P.nv;
  int64_t sx = 0, sy = 0, sz = 0;
  for (int i = 0; i < P.nv; ++i) { sx += P.v[i].x; sy += P.v[i].y; sz += P.v[i].z; }
  m[0] = (double)sx * s; m[1] = (double)sy * s; m[2] = (double)sz * s;
}

static inline double poly_pair_len2(const PolyI &P, int i, int j, double invD0) {
  double s = std::ldexp(invD0, -(int)P.sh);
  double dx = (double)(P.v[i].x - P.v[j].x) * s;
  double dy = (double)(P.v[i].y - P.v[j].y) * s;
  double dz = (double)(P.v[i].z - P.v[j].z) * s;
  return dx*dx + dy*dy + dz*dz;
}

static inline double poly_diam(const PolyI &P, double invD0) {
  double best = 0.0;
  for (int i = 0; i < P.nv; ++i)
    for (int j = i + 1; j < P.nv; ++j)
      best = std::max(best, poly_pair_len2(P, i, j, invD0));
  return std::sqrt(best);
}

static uint8_t split_poly(const PolyI &P, double invD0, PolyI &out1, PolyI &out2) {
  if (P.nv == 3) {
    const int EV[3][2] = {{0,1},{1,2},{2,0}};
    int be = 0; double bl = -1.0;
    for (int e = 0; e < 3; ++e) {
      double l2 = poly_pair_len2(P, EV[e][0], EV[e][1], invD0);
      if (l2 > bl) { bl = l2; be = e; }
    }
    int vi = EV[be][0], vj = EV[be][1];
    Vec3i mid{P.v[vi].x + P.v[vj].x, P.v[vi].y + P.v[vj].y, P.v[vi].z + P.v[vj].z};
    out1.nv = 3; out1.sh = P.sh + 1;
    out2.nv = 3; out2.sh = P.sh + 1;
    for (int k = 0; k < 3; ++k) {
      out1.v[k] = out2.v[k] = {P.v[k].x * 2, P.v[k].y * 2, P.v[k].z * 2};
    }
    out1.v[vj] = mid;
    out2.v[vi] = mid;
    return (uint8_t)be;
  } else if (P.nv == 4) {
    double d02 = poly_pair_len2(P, 0, 2, invD0);
    double d13 = poly_pair_len2(P, 1, 3, invD0);
    out1.nv = 3; out1.sh = P.sh;
    out2.nv = 3; out2.sh = P.sh;
    if (d02 <= d13) {
      out1.v[0] = P.v[0]; out1.v[1] = P.v[1]; out1.v[2] = P.v[2];
      out2.v[0] = P.v[0]; out2.v[1] = P.v[2]; out2.v[2] = P.v[3];
      return 0;
    } else {
      out1.v[0] = P.v[1]; out1.v[1] = P.v[2]; out1.v[2] = P.v[3];
      out2.v[0] = P.v[1]; out2.v[1] = P.v[3]; out2.v[2] = P.v[0];
      return 1;
    }
  } else {
    int bi = 0; double bd = 1e18;
    for (int i = 0; i < 5; ++i) {
      double d = poly_pair_len2(P, i, (i + 2) % 5, invD0);
      if (d < bd) { bd = d; bi = i; }
    }
    int i0 = bi, i1 = (bi+1)%5, i2 = (bi+2)%5, i3 = (bi+3)%5, i4 = (bi+4)%5;
    out1.nv = 3; out1.sh = P.sh;
    out1.v[0] = P.v[i0]; out1.v[1] = P.v[i1]; out1.v[2] = P.v[i2];
    out2.nv = 4; out2.sh = P.sh;
    out2.v[0] = P.v[i0]; out2.v[1] = P.v[i2]; out2.v[2] = P.v[i3]; out2.v[3] = P.v[i4];
    return (uint8_t)bi;
  }
}

static double mid_triple_width(
    const double m0[3], const double m1[3], const double m2[3],
    const std::vector<Vec3i> &U, int &best_u_idx, int &sign_det, double &out_det) {
  double c0x = m1[1]*m2[2] - m1[2]*m2[1];
  double c0y = m1[2]*m2[0] - m1[0]*m2[2];
  double c0z = m1[0]*m2[1] - m1[1]*m2[0];
  double c1x = m2[1]*m0[2] - m2[2]*m0[1];
  double c1y = m2[2]*m0[0] - m2[0]*m0[2];
  double c1z = m2[0]*m0[1] - m2[1]*m0[0];
  double c2x = m0[1]*m1[2] - m0[2]*m1[1];
  double c2y = m0[2]*m1[0] - m0[0]*m1[2];
  double c2z = m0[0]*m1[1] - m0[1]*m1[0];
  double det = m0[0]*c0x + m0[1]*c0y + m0[2]*c0z;
  out_det = det;
  sign_det = (det >= 0.0) ? 1 : -1;
  double adet = std::abs(det);
  if (adet < 1e-12) { best_u_idx = 0; return 1e9; }
  double best = 1e9;
  int bu = 0;
  for (int i = 0; i < (int)U.size(); ++i) {
    double ux = (double)U[i].x, uy = (double)U[i].y, uz = (double)U[i].z;
    double val = std::abs(ux*c0x + uy*c0y + uz*c0z)
               + std::abs(ux*c1x + uy*c1y + uz*c1z)
               + std::abs(ux*c2x + uy*c2y + uz*c2z);
    if (val < best) { best = val; bu = i; }
  }
  best_u_idx = bu;
  return 2.0 * best / adet;
}

static double single_poly_worst_w(
    const PolyI &P, double invD0, const double mB[3], const double mC[3],
    const Vec3i &u, int s) {
  double sc = std::ldexp(invD0, -(int)P.sh);
  double ux = (double)u.x, uy = (double)u.y, uz = (double)u.z;
  double c0x = mB[1]*mC[2] - mB[2]*mC[1];
  double c0y = mB[2]*mC[0] - mB[0]*mC[2];
  double c0z = mB[0]*mC[1] - mB[1]*mC[0];
  double u0 = std::abs(ux*c0x + uy*c0y + uz*c0z);
  double worst = 0.0;
  for (int vi = 0; vi < P.nv; ++vi) {
    double ax = P.v[vi].x * sc, ay = P.v[vi].y * sc, az = P.v[vi].z * sc;
    double det = s * (ax*c0x + ay*c0y + az*c0z);
    if (det <= 1e-9) return 1e6;
    double c1x = mC[1]*az - mC[2]*ay, c1y = mC[2]*ax - mC[0]*az, c1z = mC[0]*ay - mC[1]*ax;
    double c2x = ay*mB[2] - az*mB[1], c2y = az*mB[0] - ax*mB[2], c2z = ax*mB[1] - ay*mB[0];
    double w = 2.0 * (u0 + std::abs(ux*c1x + uy*c1y + uz*c1z) + std::abs(ux*c2x + uy*c2y + uz*c2z)) / det;
    if (w > worst) worst = w;
  }
  return worst;
}

struct Cell {
  int8_t h_a = -1, h_b = -1, h_d = -1, h_u = -1, h_s = 1;
  int16_t h_z = -1;
  int8_t h_sym_j = -1;
  uint8_t h_sym_sig = 0;
  PolyI polys[7];
};

// Compact self-contained binary certificate format (v2):
// Header:
//   "F73B" (4B), cid (u8), k (u8), D0 (u8), sym_face (u8), orb_mask (u8), n_U (u8), n_Z (u8), rsv (u8),
//   Wp (i32), Wq (i32),
//   U[n_U] (each 3 * i8), Z[n_Z] (each 3 * i8).
// Node opcodes (pre-order recursive binary tree):
//   0x00..0x3F: SPLIT (f = op & 7, mode = (op >> 3) & 7) -> followed by child1, child2
//   0x40..0x7D: LEAF_ADM (z_idx = op - 0x40; 62 inline slots! 1 SINGLE BYTE!)
//   0x7E:       LEAF_SYM_PSI -> followed by j (u8), sig_mask (u8) (3 bytes)
//   0x7F:       LEAF_MINK_K3 (1 byte)
//   0x80..0xFF: LEAF_WIDTH (s = (op & 0x40) ? +1 : -1, triple_idx = op & 0x3F) -> followed by u_idx (u8) (2 BYTES!)
struct BufEmit {
  bool enabled = false;
  std::vector<uint8_t> data;
  int triple_id[7][7][7];

  void init_triples(int K) {
    std::memset(triple_id, -1, sizeof(triple_id));
    int tid = 0;
    for (int a = 0; a < K; ++a)
      for (int b = a + 1; b < K; ++b)
        for (int d = b + 1; d < K; ++d)
          triple_id[a][b][d] = tid++;
  }
  inline void split(uint8_t f, uint8_t mode) {
    if (!enabled) return;
    data.push_back((uint8_t)((mode << 3) | (f & 7)));
  }
  inline void width(int a, int b, int d, int s, int u_idx) {
    if (!enabled) return;
    int tid = triple_id[a][b][d];
    data.push_back((uint8_t)(0x80 | ((s > 0 ? 1 : 0) << 6) | (tid & 0x3F)));
    data.push_back((uint8_t)u_idx);
  }
  inline void adm(int z_idx) {
    if (!enabled) return;
    data.push_back((uint8_t)(0x40 + z_idx));
  }
  inline void mink_k3() {
    if (!enabled) return;
    data.push_back(0x7F);
  }
  inline void sym_psi(uint8_t j, uint8_t sig_mask) {
    if (!enabled) return;
    data.push_back(0x7E);
    data.push_back(j);
    data.push_back(sig_mask);
  }
};

struct SubStats {
  uint64_t visited = 0, p_w = 0, p_adm = 0, p_sym = 0, p_mink = 0;
  bool proved = false;
  uint64_t remaining = 0;
};

struct ClassContext {
  const ClassDefPoly &cd;
  int64_t Wp, Wq;
  double Wd, invD0;
  std::vector<Vec3i> U;
  std::vector<Vec3i> Z_adm;
  std::vector<int> orb_peers;
};

// One step of cell evaluation: returns true if pruned (and emits leaf), else returns false and fills (c1, c2, bf, mode)!
static bool eval_or_split(
    const ClassContext &ctx, const Cell &c,
    BufEmit &em, SubStats &st,
    Cell &c1, Cell &c2, uint8_t &out_bf, uint8_t &out_mode, bool &hit_depth_cap) {
  const ClassDefPoly &cd = ctx.cd;
  const int K = cd.k;
  const int j0 = cd.sym_face;
  const double Wd = ctx.Wd;
  const double invD0 = ctx.invD0;
  const auto &U = ctx.U;
  const auto &Z_adm = ctx.Z_adm;

  ++st.visited;
  hit_depth_cap = false;

  // 0. O(1) parent-hint prune!
  if (c.h_sym_j >= 0) {
    if (check_sym_psi_exact(cd, c.polys[j0], c.polys[c.h_sym_j], c.h_sym_j, c.h_sym_sig)) {
      ++st.p_sym; em.sym_psi((uint8_t)c.h_sym_j, c.h_sym_sig); return true;
    }
  }
  if (c.h_a >= 0) {
    if (check_width_poly_exact(c.polys[c.h_a], c.polys[c.h_b], c.polys[c.h_d], cd.D0, ctx.Wp, ctx.Wq, U[c.h_u], c.h_s)) {
      ++st.p_w; em.width(c.h_a, c.h_b, c.h_d, c.h_s, c.h_u); return true;
    }
  }
  if (c.h_z >= 0) {
    const Vec3i &z = Z_adm[c.h_z];
    bool ok = true;
    for (int a = 0; a < K && ok; ++a) {
      int64_t lim = cd.D0 << c.polys[a].sh;
      for (int vi = 0; vi < c.polys[a].nv; ++vi) {
        if (std::abs(dot64(c.polys[a].v[vi], z)) >= lim) { ok = false; break; }
      }
    }
    if (ok) { ++st.p_adm; em.adm(c.h_z); return true; }
  }

  double mids[7][3];
  for (int a = 0; a < K; ++a) poly_mid_double(c.polys[a], invD0, mids[a]);

  // 0b. Exact Psi-orbit symmetry check
  int best_sym_j = -1;
  uint8_t best_sym_sig = 0;
  double best_sym_gap = -1e9;
  if (!ctx.orb_peers.empty()) {
    double psi0 = 0.0;
    for (int l = 0; l < K; ++l) {
      if (l == j0) continue;
      psi0 += std::abs(mids[j0][0]*cd.S[l].x + mids[j0][1]*cd.S[l].y + mids[j0][2]*cd.S[l].z);
    }
    for (int j : ctx.orb_peers) {
      double psij = 0.0;
      uint8_t smask = 0;
      for (int i = 0; i < K; ++i) {
        if (i == j) continue;
        double v = mids[j][0]*cd.S[i].x + mids[j][1]*cd.S[i].y + mids[j][2]*cd.S[i].z;
        if (v >= 0.0) { psij += v; smask |= (1u << i); }
        else { psij -= v; }
      }
      double gap = psij - psi0;
      if (gap > best_sym_gap) { best_sym_gap = gap; best_sym_j = j; best_sym_sig = smask; }
      if (gap > 0.0) {
        if (check_sym_psi_exact(cd, c.polys[j0], c.polys[j], j, smask)) {
          ++st.p_sym; em.sym_psi((uint8_t)j, smask); return true;
        }
      }
    }
  }

  // 1. Exact ADM_FULL
  int best_z_idx = -1;
  double best_z_val = 1e9;
  for (int zi = 0; zi < (int)Z_adm.size(); ++zi) {
    const Vec3i &z = Z_adm[zi];
    double mx = 0.0;
    for (int a = 0; a < K; ++a) {
      double v = std::abs(mids[a][0]*z.x + mids[a][1]*z.y + mids[a][2]*z.z);
      if (v > mx) mx = v;
      if (mx >= 1.05 && mx >= best_z_val) break;
    }
    if (mx < best_z_val) { best_z_val = mx; best_z_idx = zi; }
    if (mx < 1.0) {
      bool ok = true;
      for (int a = 0; a < K && ok; ++a) {
        int64_t lim = cd.D0 << c.polys[a].sh;
        for (int vi = 0; vi < c.polys[a].nv; ++vi) {
          if (std::abs(dot64(c.polys[a].v[vi], z)) >= lim) { ok = false; break; }
        }
      }
      if (ok) { ++st.p_adm; em.adm(zi); return true; }
    }
  }

  // 2. Exact MINKOWSKI_VOL (k == 3)
  if (K == 3) {
    int du, ds; double dm;
    mid_triple_width(mids[0], mids[1], mids[2], U, du, ds, dm);
    if (std::abs(dm) < 1.0) {
      if (check_minkowski_k3_exact(c.polys[0], c.polys[1], c.polys[2], cd.D0)) {
        ++st.p_mink; em.mink_k3(); return true;
      }
    }
  }

  // 3. Exact WIDTH_TRIPLE across ALL C(K, 3) triples
  double best_w_valid = 1e9;
  double best_score_w = 1e18;
  int bt0 = 0, bt1 = 1, bt2 = 2, btu = 0, bts = 1;
  double diams[7];
  for (int a = 0; a < K; ++a) diams[a] = poly_diam(c.polys[a], invD0);

  for (int a = 0; a < K; ++a) {
    for (int b = a + 1; b < K; ++b) {
      for (int d = b + 1; d < K; ++d) {
        int bu, sgn; double det_m;
        double mw = mid_triple_width(mids[a], mids[b], mids[d], U, bu, sgn, det_m);
        double adet = std::abs(det_m);
        if (mw <= Wd) {
          if (check_width_poly_exact(c.polys[a], c.polys[b], c.polys[d], cd.D0, ctx.Wp, ctx.Wq, U[bu], sgn)) {
            ++st.p_w; em.width(a, b, d, sgn, bu); return true;
          }
          for (int ui = 0; ui < std::min((int)U.size(), 13); ++ui) {
            if (ui == bu) continue;
            if (check_width_poly_exact(c.polys[a], c.polys[b], c.polys[d], cd.D0, ctx.Wp, ctx.Wq, U[ui], sgn)) {
              ++st.p_w; em.width(a, b, d, sgn, ui); return true;
            }
          }
        }
        if (adet >= 0.03) {
          double sc = mw + 0.015 / (adet + 0.03);
          if (sc < best_score_w) {
            best_score_w = sc;
            best_w_valid = mw;
            bt0 = a; bt1 = b; bt2 = d; btu = bu; bts = sgn;
          }
        }
      }
    }
  }

  uint8_t min_sh = 255, max_sh = 0;
  for (int a = 0; a < K; ++a) {
    if (c.polys[a].sh < min_sh) min_sh = c.polys[a].sh;
    if (c.polys[a].sh > max_sh) max_sh = c.polys[a].sh;
  }
  if (max_sh >= 28) {
    hit_depth_cap = true;
    return false;
  }

  int bf = -1;
  bool decided = false;
  if (best_sym_j >= 0 && best_sym_gap > 0.25 && (best_sym_gap > 0.50 || best_w_valid >= Wd - 0.30)) {
    if (c.polys[j0].sh <= c.polys[best_sym_j].sh + 2 && diams[j0] >= diams[best_sym_j]) bf = j0;
    else bf = best_sym_j;
    decided = true;
  }

  if (!decided) {
    bool do_adm = (best_z_idx >= 0 && (best_z_val < 0.90 || (best_w_valid >= Wd - 0.12 && best_z_val < 0.995)));
    if (do_adm) {
      const Vec3i &z = Z_adm[best_z_idx];
      uint8_t min_vsh = 255;
      double vmax_a[7];
      bool viol[7] = {false,false,false,false,false,false,false};
      for (int a = 0; a < K; ++a) {
        double sc_a = std::ldexp(invD0, -(int)c.polys[a].sh);
        double vmax = 0.0;
        for (int vi = 0; vi < c.polys[a].nv; ++vi) vmax = std::max(vmax, std::abs(dot64(c.polys[a].v[vi], z)) * sc_a);
        vmax_a[a] = vmax;
        if (vmax >= 1.0) {
          viol[a] = true;
          if (c.polys[a].sh < min_vsh) min_vsh = c.polys[a].sh;
        }
      }
      if (min_vsh != 255 && !(best_z_val > 0.94 && min_vsh > min_sh + 4)) {
        double bsc = -1.0;
        for (int a = 0; a < K; ++a) {
          if (!viol[a] || c.polys[a].sh > min_vsh + 3) continue;
          double sc = (vmax_a[a] - best_z_val + 0.02) * diams[a];
          if (sc > bsc) { bsc = sc; bf = a; }
        }
        if (bf >= 0) decided = true;
      }
    }
  }

  if (!decided && best_w_valid < Wd) {
    int tri3[3] = {bt0, bt1, bt2};
    double sens[3];
    sens[0] = single_poly_worst_w(c.polys[bt0], invD0, mids[bt1], mids[bt2], U[btu], bts);
    sens[1] = single_poly_worst_w(c.polys[bt1], invD0, mids[bt2], mids[bt0], U[btu], bts);
    sens[2] = single_poly_worst_w(c.polys[bt2], invD0, mids[bt0], mids[bt1], U[btu], bts);
    uint8_t t_min_sh = std::min({c.polys[bt0].sh, c.polys[bt1].sh, c.polys[bt2].sh});
    int best_m = 0;
    double best_sc = -1.0;
    for (int m = 0; m < 3; ++m) {
      int a = tri3[m];
      if (c.polys[a].sh > t_min_sh + 3) continue;
      double sc = std::max(0.02, std::min(sens[m] - best_w_valid, 20.0)) * diams[a];
      if (sc > best_sc) { best_sc = sc; best_m = m; }
    }
    bf = tri3[best_m];
    decided = true;
  }

  if (!decided) {
    if (best_sym_j >= 0 && best_sym_gap > 0.02) {
      bf = (diams[j0] >= diams[best_sym_j]) ? j0 : best_sym_j;
    } else {
      double blen = -1.0;
      for (int a = 0; a < K; ++a) {
        if (diams[a] > blen) { blen = diams[a]; bf = a; }
      }
    }
  }

  c1 = c; c2 = c;
  out_bf = (uint8_t)bf;
  out_mode = split_poly(c.polys[bf], invD0, c1.polys[bf], c2.polys[bf]);
  if (best_w_valid < Wd) {
    c1.h_a = c2.h_a = (int8_t)bt0;
    c1.h_b = c2.h_b = (int8_t)bt1;
    c1.h_d = c2.h_d = (int8_t)bt2;
    c1.h_u = c2.h_u = (int8_t)btu;
    c1.h_s = c2.h_s = (int8_t)bts;
  } else {
    c1.h_a = c2.h_a = -1;
  }
  c1.h_z = c2.h_z = (int16_t)best_z_idx;
  if (best_sym_j >= 0 && best_sym_gap > 0.0) {
    c1.h_sym_j = c2.h_sym_j = (int8_t)best_sym_j;
    c1.h_sym_sig = c2.h_sym_sig = best_sym_sig;
  } else {
    c1.h_sym_j = c2.h_sym_j = -1;
  }
  return false;
}

static SubStats solve_subtree_dfs(
    const ClassContext &ctx, const Cell &root, uint64_t max_nodes, BufEmit &em) {
  SubStats st;
  std::vector<Cell> stack;
  stack.reserve(256);
  stack.push_back(root);
  while (!stack.empty() && st.visited < max_nodes) {
    Cell c = stack.back();
    stack.pop_back();
    Cell c1, c2;
    uint8_t bf = 0, mode = 0;
    bool cap = false;
    if (eval_or_split(ctx, c, em, st, c1, c2, bf, mode, cap)) continue;
    if (cap) { stack.push_back(c); break; }
    em.split(bf, mode);
    stack.push_back(c2);
    stack.push_back(c1);
  }
  st.proved = stack.empty();
  st.remaining = stack.size();
  return st;
}

// Top-of-tree node for deterministic intra-class parallel execution!
struct TopNode {
  bool is_leaf = false;
  bool is_frontier = false;
  int frontier_id = -1;
  uint8_t split_byte = 0;
  std::vector<uint8_t> leaf_bytes;
  std::unique_ptr<TopNode> left, right;
};

static std::unique_ptr<TopNode> build_top_tree(
    const ClassContext &ctx, const Cell &c, int depth, int target_depth,
    bool emit_cert, SubStats &top_st, std::vector<Cell> &frontiers) {
  auto node = std::make_unique<TopNode>();
  if (depth >= target_depth) {
    node->is_frontier = true;
    node->frontier_id = (int)frontiers.size();
    frontiers.push_back(c);
    return node;
  }
  BufEmit em;
  em.enabled = emit_cert;
  em.init_triples(ctx.cd.k);
  Cell c1, c2;
  uint8_t bf = 0, mode = 0;
  bool cap = false;
  if (eval_or_split(ctx, c, em, top_st, c1, c2, bf, mode, cap)) {
    node->is_leaf = true;
    node->leaf_bytes = std::move(em.data);
    return node;
  }
  if (cap) {
    node->is_frontier = true;
    node->frontier_id = (int)frontiers.size();
    frontiers.push_back(c);
    return node;
  }
  node->split_byte = (uint8_t)((mode << 3) | (bf & 7));
  node->left = build_top_tree(ctx, c1, depth + 1, target_depth, emit_cert, top_st, frontiers);
  node->right = build_top_tree(ctx, c2, depth + 1, target_depth, emit_cert, top_st, frontiers);
  return node;
}

static void stream_top_tree(const TopNode *n, const std::vector<std::vector<uint8_t>> &fbufs, FILE *fp, uint64_t &tot_bytes) {
  if (n->is_leaf) {
    if (!n->leaf_bytes.empty()) {
      std::fwrite(n->leaf_bytes.data(), 1, n->leaf_bytes.size(), fp);
      tot_bytes += n->leaf_bytes.size();
    }
    return;
  }
  if (n->is_frontier) {
    const auto &b = fbufs[n->frontier_id];
    if (!b.empty()) {
      std::fwrite(b.data(), 1, b.size(), fp);
      tot_bytes += b.size();
    }
    return;
  }
  std::fwrite(&n->split_byte, 1, 1, fp);
  tot_bytes += 1;
  stream_top_tree(n->left.get(), fbufs, fp, tot_bytes);
  stream_top_tree(n->right.get(), fbufs, fp, tot_bytes);
}

static bool solve_class_parallel(
    const ClassDefPoly &cd, int64_t Wp, int64_t Wq,
    uint64_t max_nodes_per_sub, int n_threads,
    const std::string &cert_dir, SubStats &out_st, uint64_t &out_bytes, double &out_secs) {
  auto t0 = std::chrono::steady_clock::now();
  ClassContext ctx{cd, Wp, Wq, (double)Wp / (double)Wq, 1.0 / (double)cd.D0, make_U(2), make_Z_adm(cd, 2), {}};
  for (int j = 0; j < cd.k; ++j) {
    if (j != cd.sym_face && (cd.orb_mask & (1u << j))) ctx.orb_peers.push_back(j);
  }
  // Sanity: Z_adm must fit in 62 inline slots (0x40..0x7D)
  if (ctx.Z_adm.size() > 62) {
    std::fprintf(stderr, "FATAL: Z_adm size %zu > 62 for class %d\n", ctx.Z_adm.size(), cd.id);
    std::exit(2);
  }

  Cell root{};
  for (int a = 0; a < cd.k; ++a) root.polys[a] = cd.root_polys[a];

  // Use depth 7 (<= 128 subtrees) for hard classes (k >= 5 or Class 4/5) to saturate all cores!
  int top_depth = (n_threads > 1 && (cd.k >= 5 || cd.id == 4 || cd.id == 5)) ? 7 : 0;
  bool do_emit = !cert_dir.empty();
  SubStats tot_st;
  std::vector<Cell> frontiers;
  auto top = build_top_tree(ctx, root, 0, top_depth, do_emit, tot_st, frontiers);

  int nf = (int)frontiers.size();
  std::vector<SubStats> fstats(nf);
  std::vector<std::vector<uint8_t>> fbufs(nf);
  std::atomic<int> next_f{0};

  int nt = std::min(nf, std::max(1, n_threads));
  std::vector<std::thread> workers;
  for (int ti = 0; ti < nt; ++ti) {
    workers.emplace_back([&]() {
      while (true) {
        int fi = next_f.fetch_add(1);
        if (fi >= nf) break;
        BufEmit em;
        em.enabled = do_emit;
        em.init_triples(cd.k);
        if (do_emit) em.data.reserve(65536);
        fstats[fi] = solve_subtree_dfs(ctx, frontiers[fi], max_nodes_per_sub, em);
        if (do_emit) fbufs[fi] = std::move(em.data);
      }
    });
  }
  for (auto &w : workers) w.join();

  bool all_ok = true;
  for (int fi = 0; fi < nf; ++fi) {
    tot_st.visited += fstats[fi].visited;
    tot_st.p_w += fstats[fi].p_w;
    tot_st.p_adm += fstats[fi].p_adm;
    tot_st.p_sym += fstats[fi].p_sym;
    tot_st.p_mink += fstats[fi].p_mink;
    tot_st.remaining += fstats[fi].remaining;
    if (!fstats[fi].proved) all_ok = false;
  }
  tot_st.proved = all_ok;

  uint64_t bytes = 0;
  if (do_emit && all_ok) {
    char fname[512];
    std::snprintf(fname, sizeof(fname), "%s/cert_c%02d.bin", cert_dir.c_str(), cd.id);
    FILE *fp = std::fopen(fname, "wb");
    if (!fp) { std::perror("fopen"); std::exit(2); }
    uint8_t hdr[20] = {
      'F','7','3','B',
      (uint8_t)cd.id, (uint8_t)cd.k, (uint8_t)cd.D0, (uint8_t)cd.sym_face,
      cd.orb_mask, (uint8_t)ctx.U.size(), (uint8_t)ctx.Z_adm.size(), 0,
      0,0,0,0, 0,0,0,0
    };
    int32_t wp32 = (int32_t)Wp, wq32 = (int32_t)Wq;
    std::memcpy(hdr + 12, &wp32, 4);
    std::memcpy(hdr + 16, &wq32, 4);
    std::fwrite(hdr, 1, 20, fp); bytes += 20;
    for (const auto &u : ctx.U) {
      int8_t xyz[3] = {(int8_t)u.x, (int8_t)u.y, (int8_t)u.z};
      std::fwrite(xyz, 1, 3, fp); bytes += 3;
    }
    for (const auto &z : ctx.Z_adm) {
      int8_t xyz[3] = {(int8_t)z.x, (int8_t)z.y, (int8_t)z.z};
      std::fwrite(xyz, 1, 3, fp); bytes += 3;
    }
    stream_top_tree(top.get(), fbufs, fp, bytes);
    std::fclose(fp);
  }

  out_st = tot_st;
  out_bytes = bytes;
  out_secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  return all_ok;
}

int main(int argc, char **argv) {
  int64_t Wp = (argc >= 2) ? std::atoll(argv[1]) : 335;
  int64_t Wq = (argc >= 3) ? std::atoll(argv[2]) : 100;
  uint64_t max_nodes_sub = (argc >= 4) ? std::strtoull(argv[3], nullptr, 10) : 20000000ULL;
  int n_threads = (argc >= 5) ? std::atoi(argv[4]) : 6;
  std::string cert_dir = (argc >= 6 && std::strcmp(argv[5], "-") != 0) ? argv[5] : "";
  int only_cid = (argc >= 7) ? std::atoi(argv[6]) : 0;

  auto classes = get_all_15_poly_classes();
  double flt_ub = 1.0 + 2.0 / std::sqrt(3.0) + 0.5 * ((double)Wp / (double)Wq);
  std::printf("=== EXACT __int128 PROD SOLVER (INTRA-CLASS %dT, cert=%s) Flt_0(3) <= %lld/%lld (%.5f) => Flt(3) <= %.6f ===\n",
              n_threads, cert_dir.empty() ? "OFF" : cert_dir.c_str(),
              (long long)Wp, (long long)Wq, (double)Wp / (double)Wq, flt_ub);
  std::fflush(stdout);

  int n_proved = 0;
  uint64_t tot_nodes = 0, tot_bytes = 0;
  auto t_all0 = std::chrono::steady_clock::now();
  for (const auto &cd : classes) {
    if (only_cid != 0 && cd.id != only_cid) continue;
    SubStats st; uint64_t bytes = 0; double dt = 0.0;
    bool ok = solve_class_parallel(cd, Wp, Wq, max_nodes_sub, n_threads, cert_dir, st, bytes, dt);
    if (ok) ++n_proved;
    tot_nodes += st.visited;
    tot_bytes += bytes;
    std::printf("Class %2d (k=%d,D=%d,sym=%2dx): %-10s in %6.2fs | nodes=%10llu (w=%llu, adm=%llu, sym=%llu, mink=%llu) cert=%6.2fMB rem=%llu\n",
                cd.id, cd.k, cd.dmax, cd.total_sym,
                ok ? "PROVED!!" : "OPEN",
                dt, (unsigned long long)st.visited,
                (unsigned long long)st.p_w, (unsigned long long)st.p_adm,
                (unsigned long long)st.p_sym, (unsigned long long)st.p_mink,
                (double)bytes / (1024.0 * 1024.0), (unsigned long long)st.remaining);
    std::fflush(stdout);
  }
  double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all0).count();
  std::printf("=== SUMMARY: %d/%d PROVED | total_nodes=%llu | total_cert=%.2f MB | wall=%.2fs ===\n",
              n_proved, only_cid ? 1 : (int)classes.size(),
              (unsigned long long)tot_nodes, (double)tot_bytes / (1024.0 * 1024.0), dt_all);
  return (n_proved == (only_cid ? 1 : (int)classes.size())) ? 0 : 1;
}
