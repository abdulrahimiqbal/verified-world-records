/*
 * Independent Zero-Float Exact __int128 Certificate Verifier for Flt(3) (73a)
 *
 * ZERO floating-point types or operations anywhere in this file.
 * ZERO shared headers or code with the certificate generator.
 *
 * Build: cc -O3 -std=c11 -Wall -Wextra -Werror -pthread verify_73a_exact.c -o verify_73a_exact
 * Usage: ./verify_73a_exact classes_15_spec.txt <cert_dir> <Wp> <Wq> <Bp> <Bq> [--self-test]
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128_t i128;

typedef struct { int64_t x, y, z; } V3;
typedef struct { V3 v[6]; int nv; int sh; } Poly;
typedef struct { int64_t m[3][3]; } Mat3;

typedef struct {
  int id, k, dmax, D0, sym_face, n_stab, n_orb;
  uint8_t orb_mask;
  V3 S[7];
  Mat3 stab[24];
  int orb_j[7];
  Mat3 orb_A[7];
  Poly full_poly[7];
  Poly dom_poly;
} ClassSpec;

static inline i128 iabs128(i128 x) { return x < 0 ? -x : x; }
static inline int64_t iabs64(int64_t x) { return x < 0 ? -x : x; }

static inline V3 vsub(V3 a, V3 b) { V3 r = {a.x - b.x, a.y - b.y, a.z - b.z}; return r; }
static inline i128 vdot128(V3 a, V3 b) { return (i128)a.x * b.x + (i128)a.y * b.y + (i128)a.z * b.z; }
static inline void vcross128(V3 a, V3 b, i128 *cx, i128 *cy, i128 *cz) {
  *cx = (i128)a.y * b.z - (i128)a.z * b.y;
  *cy = (i128)a.z * b.x - (i128)a.x * b.z;
  *cz = (i128)a.x * b.y - (i128)a.y * b.x;
}
static inline i128 dot_v3_128(V3 a, i128 bx, i128 by, i128 bz) {
  return (i128)a.x * bx + (i128)a.y * by + (i128)a.z * bz;
}

static int64_t mat3_det(Mat3 A) {
  return A.m[0][0] * (A.m[1][1] * A.m[2][2] - A.m[1][2] * A.m[2][1])
       - A.m[0][1] * (A.m[1][0] * A.m[2][2] - A.m[1][2] * A.m[2][0])
       + A.m[0][2] * (A.m[1][0] * A.m[2][1] - A.m[1][1] * A.m[2][0]);
}

static V3 mat3_vec(Mat3 A, V3 v) {
  V3 r = {
    A.m[0][0] * v.x + A.m[0][1] * v.y + A.m[0][2] * v.z,
    A.m[1][0] * v.x + A.m[1][1] * v.y + A.m[1][2] * v.z,
    A.m[2][0] * v.x + A.m[2][1] * v.y + A.m[2][2] * v.z
  };
  return r;
}

static int v3_eq(V3 a, V3 b) { return a.x == b.x && a.y == b.y && a.z == b.z; }
static int v3_pm_eq(V3 a, V3 b) {
  return v3_eq(a, b) || (a.x == -b.x && a.y == -b.y && a.z == -b.z);
}
static int mat3_eq(Mat3 A, Mat3 B) {
  for (int i = 0; i < 3; ++i)
    for (int j = 0; j < 3; ++j)
      if (A.m[i][j] != B.m[i][j]) return 0;
  return 1;
}

static int in_Spm(const ClassSpec *cs, V3 v) {
  for (int i = 0; i < cs->k; ++i)
    if (v3_pm_eq(v, cs->S[i])) return 1;
  return 0;
}

static i128 poly_area_proj(const Poly *P, V3 z) {
  i128 tot = 0;
  for (int i = 1; i + 1 < P->nv; ++i) {
    i128 cx, cy, cz;
    vcross128(vsub(P->v[i], P->v[0]), vsub(P->v[i + 1], P->v[0]), &cx, &cy, &cz);
    i128 d = dot_v3_128(z, cx, cy, cz);
    if (d <= 0) return -1;
    tot += d;
  }
  return tot;
}

static int verify_class_spec(const ClassSpec *cs) {
  if (cs->k < 3 || cs->k > 7 || cs->D0 <= 0 || cs->sym_face < 0 || cs->sym_face >= cs->k) return 0;
  /* 1. Verify all STAB matrices are distinct elements of GL(3,Z) preserving +-S and fixing +S[sym_face] */
  for (int s = 0; s < cs->n_stab; ++s) {
    if (iabs64(mat3_det(cs->stab[s])) != 1) return 0;
    for (int t = 0; t < s; ++t) if (mat3_eq(cs->stab[s], cs->stab[t])) return 0;
    for (int i = 0; i < cs->k; ++i) {
      if (!in_Spm(cs, mat3_vec(cs->stab[s], cs->S[i]))) return 0;
    }
    if (!v3_eq(mat3_vec(cs->stab[s], cs->S[cs->sym_face]), cs->S[cs->sym_face])) return 0;
  }
  /* 2. Verify all ORB coset witness matrices are in GL(3,Z), preserve +-S, and map S[j] -> +S[sym_face] */
  for (int o = 0; o < cs->n_orb; ++o) {
    int j = cs->orb_j[o];
    if (j < 0 || j >= cs->k) return 0;
    if (iabs64(mat3_det(cs->orb_A[o])) != 1) return 0;
    for (int i = 0; i < cs->k; ++i) {
      if (!in_Spm(cs, mat3_vec(cs->orb_A[o], cs->S[i]))) return 0;
    }
    if (!v3_eq(mat3_vec(cs->orb_A[o], cs->S[j]), cs->S[cs->sym_face])) return 0;
  }
  /* 3. Verify every FULLPOLY and DOMPOLY lies in F_j^*(S) and is strictly convex CCW around S[j] */
  for (int j = 0; j < cs->k; ++j) {
    const Poly *P = &cs->full_poly[j];
    if (P->nv < 3 || P->nv > 6) return 0;
    for (int vi = 0; vi < P->nv; ++vi) {
      if (vdot128(P->v[vi], cs->S[j]) != cs->D0) return 0;
      for (int i = 0; i < cs->k; ++i) {
        if (iabs128(vdot128(P->v[vi], cs->S[i])) > cs->D0) return 0;
      }
      V3 a = P->v[vi], b = P->v[(vi + 1) % P->nv], c = P->v[(vi + 2) % P->nv];
      i128 cx, cy, cz;
      vcross128(vsub(b, a), vsub(c, b), &cx, &cy, &cz);
      if (dot_v3_128(cs->S[j], cx, cy, cz) <= 0) return 0;
    }
  }
  {
    int j0 = cs->sym_face;
    const Poly *D = &cs->dom_poly;
    if (D->nv < 3 || D->nv > 6) return 0;
    for (int vi = 0; vi < D->nv; ++vi) {
      if (vdot128(D->v[vi], cs->S[j0]) != cs->D0) return 0;
      for (int i = 0; i < cs->k; ++i) {
        if (iabs128(vdot128(D->v[vi], cs->S[i])) > cs->D0) return 0;
      }
      V3 a = D->v[vi], b = D->v[(vi + 1) % D->nv], c = D->v[(vi + 2) % D->nv];
      i128 cx, cy, cz;
      vcross128(vsub(b, a), vsub(c, b), &cx, &cy, &cz);
      if (dot_v3_128(cs->S[j0], cx, cy, cz) <= 0) return 0;
    }
    i128 area_dom = poly_area_proj(D, cs->S[j0]);
    i128 area_full = poly_area_proj(&cs->full_poly[j0], cs->S[j0]);
    if (area_dom <= 0 || area_full <= 0) return 0;
    if (area_dom * cs->n_stab != area_full) return 0;
  }
  return 1;
}

static int load_specs(const char *path, ClassSpec specs[15]) {
  FILE *fp = fopen(path, "r");
  if (!fp) { perror("fopen spec"); return 0; }
  char tok[64];
  int ncls = 0;
  if (fscanf(fp, "%63s %d", tok, &ncls) != 2 || strcmp(tok, "CLASSES") != 0 || ncls != 15) {
    fclose(fp); return 0;
  }
  for (int ci = 0; ci < 15; ++ci) {
    ClassSpec *cs = &specs[ci];
    memset(cs, 0, sizeof(*cs));
    if (fscanf(fp, "%63s %d %d %d %d %d %d %d", tok,
               &cs->id, &cs->k, &cs->dmax, &cs->D0, &cs->sym_face, &cs->n_stab, &cs->n_orb) != 8
        || strcmp(tok, "CLASS") != 0 || cs->id != ci + 1) {
      fclose(fp); return 0;
    }
    for (int i = 0; i < cs->k; ++i) {
      if (fscanf(fp, "%63s %lld %lld %lld", tok,
                 (long long *)&cs->S[i].x, (long long *)&cs->S[i].y, (long long *)&cs->S[i].z) != 4
          || strcmp(tok, "S") != 0) { fclose(fp); return 0; }
    }
    for (int s = 0; s < cs->n_stab; ++s) {
      if (fscanf(fp, "%63s", tok) != 1 || strcmp(tok, "STAB") != 0) { fclose(fp); return 0; }
      for (int r = 0; r < 3; ++r)
        for (int c = 0; c < 3; ++c)
          if (fscanf(fp, "%lld", (long long *)&cs->stab[s].m[r][c]) != 1) { fclose(fp); return 0; }
    }
    cs->orb_mask = 0;
    for (int o = 0; o < cs->n_orb; ++o) {
      if (fscanf(fp, "%63s %d", tok, &cs->orb_j[o]) != 2 || strcmp(tok, "ORB") != 0) { fclose(fp); return 0; }
      cs->orb_mask |= (uint8_t)(1u << cs->orb_j[o]);
      for (int r = 0; r < 3; ++r)
        for (int c = 0; c < 3; ++c)
          if (fscanf(fp, "%lld", (long long *)&cs->orb_A[o].m[r][c]) != 1) { fclose(fp); return 0; }
    }
    for (int j = 0; j < cs->k; ++j) {
      int fj = -1, nv = 0;
      if (fscanf(fp, "%63s %d %d", tok, &fj, &nv) != 3 || strcmp(tok, "FULLPOLY") != 0 || fj != j) {
        fclose(fp); return 0;
      }
      cs->full_poly[j].nv = nv; cs->full_poly[j].sh = 0;
      for (int vi = 0; vi < nv; ++vi)
        if (fscanf(fp, "%lld %lld %lld",
                   (long long *)&cs->full_poly[j].v[vi].x,
                   (long long *)&cs->full_poly[j].v[vi].y,
                   (long long *)&cs->full_poly[j].v[vi].z) != 3) { fclose(fp); return 0; }
    }
    int dj = -1, dnv = 0;
    if (fscanf(fp, "%63s %d %d", tok, &dj, &dnv) != 3 || strcmp(tok, "DOMPOLY") != 0 || dj != cs->sym_face) {
      fclose(fp); return 0;
    }
    cs->dom_poly.nv = dnv; cs->dom_poly.sh = 0;
    for (int vi = 0; vi < dnv; ++vi)
      if (fscanf(fp, "%lld %lld %lld",
                 (long long *)&cs->dom_poly.v[vi].x,
                 (long long *)&cs->dom_poly.v[vi].y,
                 (long long *)&cs->dom_poly.v[vi].z) != 3) { fclose(fp); return 0; }
    if (!verify_class_spec(cs)) {
      fprintf(stderr, "SPEC VERIFICATION FAILED for Class %d!\n", cs->id);
      fclose(fp); return 0;
    }
  }
  fclose(fp);
  return 1;
}

/* Exact leaf checks */
static int check_width_exact(const Poly *A, const Poly *B, const Poly *C,
                             int64_t D0, int64_t Wp, int64_t Wq, V3 u, int s) {
  if (A->sh > 30 || B->sh > 30 || C->sh > 30) return 0;
  if (u.x == 0 && u.y == 0 && u.z == 0) return 0;
  i128 sA = (i128)1 << A->sh, sB = (i128)1 << B->sh, sC = (i128)1 << C->sh;
  i128 multL = (i128)2 * Wq * D0;
  i128 Wp128 = (i128)Wp;
  for (int i = 0; i < A->nv; ++i) {
    V3 n0 = A->v[i];
    for (int j = 0; j < B->nv; ++j) {
      V3 n1 = B->v[j];
      i128 c2x, c2y, c2z;
      vcross128(n0, n1, &c2x, &c2y, &c2z);
      i128 u2 = iabs128(dot_v3_128(u, c2x, c2y, c2z)) * sC;
      for (int k = 0; k < C->nv; ++k) {
        V3 n2 = C->v[k];
        i128 det = dot_v3_128(n2, c2x, c2y, c2z);
        i128 sdet = (s > 0) ? det : -det;
        if (sdet <= 0) return 0;
        i128 c0x, c0y, c0z, c1x, c1y, c1z;
        vcross128(n1, n2, &c0x, &c0y, &c0z);
        vcross128(n2, n0, &c1x, &c1y, &c1z);
        i128 u0 = iabs128(dot_v3_128(u, c0x, c0y, c0z)) * sA;
        i128 u1 = iabs128(dot_v3_128(u, c1x, c1y, c1z)) * sB;
        if (multL * (u0 + u1 + u2) > Wp128 * sdet) return 0;
      }
    }
  }
  return 1;
}

static int check_adm_exact(const Poly polys[7], int K, int64_t D0, V3 z) {
  for (int a = 0; a < K; ++a) {
    if (polys[a].sh > 30) return 0;
    i128 lim = (i128)D0 << polys[a].sh;
    for (int vi = 0; vi < polys[a].nv; ++vi) {
      if (iabs128(vdot128(polys[a].v[vi], z)) >= lim) return 0;
    }
  }
  return 1;
}

static int check_mink_k3_exact(const Poly polys[7], int K, int64_t D0) {
  if (K != 3) return 0;
  const Poly *A = &polys[0], *B = &polys[1], *C = &polys[2];
  if (A->sh > 30 || B->sh > 30 || C->sh > 30) return 0;
  i128 thresh = (i128)D0 * D0 * D0 * ((i128)1 << (A->sh + B->sh + C->sh));
  for (int i = 0; i < A->nv; ++i) {
    for (int j = 0; j < B->nv; ++j) {
      i128 c2x, c2y, c2z;
      vcross128(A->v[i], B->v[j], &c2x, &c2y, &c2z);
      for (int k = 0; k < C->nv; ++k) {
        if (iabs128(dot_v3_128(C->v[k], c2x, c2y, c2z)) >= thresh) return 0;
      }
    }
  }
  return 1;
}

static int check_sym_psi_exact(const ClassSpec *cs, const Poly polys[7], int j, uint8_t sig_mask) {
  int j0 = cs->sym_face;
  if (j < 0 || j >= cs->k || j == j0 || !(cs->orb_mask & (1u << j))) return 0;
  const Poly *P0 = &polys[j0], *Pj = &polys[j];
  if (P0->sh > 30 || Pj->sh > 30) return 0;
  i128 M0 = 0;
  for (int vi = 0; vi < P0->nv; ++vi) {
    i128 s = 0;
    for (int l = 0; l < cs->k; ++l) {
      if (l == j0) continue;
      s += iabs128(vdot128(P0->v[vi], cs->S[l]));
    }
    if (s > M0) M0 = s;
  }
  V3 Zsig = {0, 0, 0};
  for (int i = 0; i < cs->k; ++i) {
    if (i == j) continue;
    int64_t sg = (sig_mask & (1u << i)) ? 1 : -1;
    Zsig.x += sg * cs->S[i].x;
    Zsig.y += sg * cs->S[i].y;
    Zsig.z += sg * cs->S[i].z;
  }
  i128 rhs = M0 * ((i128)1 << Pj->sh);
  i128 sh0 = (i128)1 << P0->sh;
  for (int vi = 0; vi < Pj->nv; ++vi) {
    if (vdot128(Pj->v[vi], Zsig) * sh0 <= rhs) return 0;
  }
  return 1;
}

static int apply_split(const Poly *P, int mode, Poly *c1, Poly *c2) {
  if (P->nv == 3) {
    static const int EV[3][2] = {{0, 1}, {1, 2}, {2, 0}};
    if (mode < 0 || mode >= 3 || P->sh >= 30) return 0;
    int vi = EV[mode][0], vj = EV[mode][1];
    V3 mid = {P->v[vi].x + P->v[vj].x, P->v[vi].y + P->v[vj].y, P->v[vi].z + P->v[vj].z};
    c1->nv = 3; c1->sh = P->sh + 1;
    c2->nv = 3; c2->sh = P->sh + 1;
    for (int k = 0; k < 3; ++k) {
      V3 dbl = {P->v[k].x * 2, P->v[k].y * 2, P->v[k].z * 2};
      c1->v[k] = dbl; c2->v[k] = dbl;
    }
    c1->v[vj] = mid;
    c2->v[vi] = mid;
    return 1;
  } else if (P->nv == 4) {
    c1->nv = 3; c1->sh = P->sh;
    c2->nv = 3; c2->sh = P->sh;
    if (mode == 0) {
      c1->v[0] = P->v[0]; c1->v[1] = P->v[1]; c1->v[2] = P->v[2];
      c2->v[0] = P->v[0]; c2->v[1] = P->v[2]; c2->v[2] = P->v[3];
      return 1;
    } else if (mode == 1) {
      c1->v[0] = P->v[1]; c1->v[1] = P->v[2]; c1->v[2] = P->v[3];
      c2->v[0] = P->v[1]; c2->v[1] = P->v[3]; c2->v[2] = P->v[0];
      return 1;
    }
    return 0;
  } else if (P->nv == 5) {
    if (mode < 0 || mode >= 5) return 0;
    int i0 = mode, i1 = (mode + 1) % 5, i2 = (mode + 2) % 5, i3 = (mode + 3) % 5, i4 = (mode + 4) % 5;
    c1->nv = 3; c1->sh = P->sh;
    c1->v[0] = P->v[i0]; c1->v[1] = P->v[i1]; c1->v[2] = P->v[i2];
    c2->nv = 4; c2->sh = P->sh;
    c2->v[0] = P->v[i0]; c2->v[1] = P->v[i2]; c2->v[2] = P->v[i3]; c2->v[3] = P->v[i4];
    return 1;
  }
  return 0;
}

typedef struct {
  const uint8_t *buf;
  size_t len, pos;
  const ClassSpec *cs;
  int64_t Wp, Wq;
  int n_U, n_Z;
  V3 U[256];
  V3 Z[256];
  int triple_map[64][3];
  int n_triples;
  uint64_t n_nodes, n_splits, n_w, n_adm, n_sym, n_mink;
  int max_depth;
} Verifier;

typedef struct { Poly polys[7]; } Frame;

static int verify_buffer(const ClassSpec *cs, const uint8_t *buf, size_t len,
                         int64_t exp_Wp, int64_t exp_Wq, Verifier *out_v, int quiet) {
  Verifier v;
  memset(&v, 0, sizeof(v));
  v.buf = buf; v.len = len; v.cs = cs;
  if (len < 20 || memcmp(buf, "F73B", 4) != 0) {
    if (!quiet) fprintf(stderr, "FAIL[c%d]: bad magic/length\n", cs->id);
    return 0;
  }
  if (buf[4] != cs->id || buf[5] != cs->k || buf[6] != cs->D0 ||
      buf[7] != cs->sym_face || buf[8] != cs->orb_mask) {
    if (!quiet) fprintf(stderr, "FAIL[c%d]: header metadata mismatch\n", cs->id);
    return 0;
  }
  v.n_U = buf[9]; v.n_Z = buf[10];
  int32_t wp32 = 0, wq32 = 0;
  memcpy(&wp32, buf + 12, 4);
  memcpy(&wq32, buf + 16, 4);
  if (wp32 != exp_Wp || wq32 != exp_Wq || wq32 <= 0) {
    if (!quiet) fprintf(stderr, "FAIL[c%d]: Wp/Wq mismatch (%d/%d vs %lld/%lld)\n", cs->id, wp32, wq32, (long long)exp_Wp, (long long)exp_Wq);
    return 0;
  }
  v.Wp = wp32; v.Wq = wq32;
  v.pos = 20;
  if (v.pos + (size_t)(v.n_U + v.n_Z) * 3 > len) {
    if (!quiet) fprintf(stderr, "FAIL[c%d]: truncated U/Z tables\n", cs->id);
    return 0;
  }
  for (int i = 0; i < v.n_U; ++i) {
    v.U[i].x = (int8_t)buf[v.pos++];
    v.U[i].y = (int8_t)buf[v.pos++];
    v.U[i].z = (int8_t)buf[v.pos++];
    if (v.U[i].x == 0 && v.U[i].y == 0 && v.U[i].z == 0) {
      if (!quiet) fprintf(stderr, "FAIL[c%d]: zero vector in U\n", cs->id);
      return 0;
    }
  }
  for (int i = 0; i < v.n_Z; ++i) {
    v.Z[i].x = (int8_t)buf[v.pos++];
    v.Z[i].y = (int8_t)buf[v.pos++];
    v.Z[i].z = (int8_t)buf[v.pos++];
    if ((v.Z[i].x == 0 && v.Z[i].y == 0 && v.Z[i].z == 0) || in_Spm(cs, v.Z[i])) {
      if (!quiet) fprintf(stderr, "FAIL[c%d]: invalid vector in Z_adm (zero or in +-S)\n", cs->id);
      return 0;
    }
  }
  /* Build canonical triple map (0 <= a < b < d < k) */
  v.n_triples = 0;
  for (int a = 0; a < cs->k; ++a)
    for (int b = a + 1; b < cs->k; ++b)
      for (int d = b + 1; d < cs->k; ++d) {
        v.triple_map[v.n_triples][0] = a;
        v.triple_map[v.n_triples][1] = b;
        v.triple_map[v.n_triples][2] = d;
        v.n_triples++;
      }

  /* Explicit stack replay of pre-order binary proof tree */
  Frame stack[512];
  int sp = 0;
  for (int j = 0; j < cs->k; ++j) {
    stack[0].polys[j] = (j == cs->sym_face) ? cs->dom_poly : cs->full_poly[j];
  }
  sp = 1;

  while (sp > 0) {
    if (sp > v.max_depth) v.max_depth = sp;
    if (v.pos >= v.len) {
      if (!quiet) fprintf(stderr, "FAIL[c%d]: unexpected EOF with %d open cells\n", cs->id, sp);
      return 0;
    }
    Frame cur = stack[--sp];
    uint8_t op = v.buf[v.pos++];
    v.n_nodes++;

    if (op < 0x40) {
      /* SPLIT */
      int f = op & 7;
      int mode = (op >> 3) & 7;
      if (f >= cs->k || sp + 2 > 512) {
        if (!quiet) fprintf(stderr, "FAIL[c%d]: invalid SPLIT f=%d sp=%d\n", cs->id, f, sp);
        return 0;
      }
      Frame c1 = cur, c2 = cur;
      if (!apply_split(&cur.polys[f], mode, &c1.polys[f], &c2.polys[f])) {
        if (!quiet) fprintf(stderr, "FAIL[c%d]: invalid split mode=%d for nv=%d sh=%d\n", cs->id, mode, cur.polys[f].nv, cur.polys[f].sh);
        return 0;
      }
      v.n_splits++;
      /* Push c2 first so c1 is verified first (pre-order!) */
      stack[sp++] = c2;
      stack[sp++] = c1;
    } else if (op < 0x7E) {
      /* LEAF_ADM */
      int zi = op - 0x40;
      if (zi >= v.n_Z || !check_adm_exact(cur.polys, cs->k, cs->D0, v.Z[zi])) {
        if (!quiet) fprintf(stderr, "FAIL[c%d]: LEAF_ADM failed at byte %zu (zi=%d)\n", cs->id, v.pos - 1, zi);
        return 0;
      }
      v.n_adm++;
    } else if (op == 0x7E) {
      /* LEAF_SYM_PSI */
      if (v.pos + 2 > v.len) return 0;
      uint8_t j = v.buf[v.pos++];
      uint8_t smask = v.buf[v.pos++];
      if (!check_sym_psi_exact(cs, cur.polys, (int)j, smask)) {
        if (!quiet) fprintf(stderr, "FAIL[c%d]: LEAF_SYM_PSI failed at byte %zu (j=%u)\n", cs->id, v.pos - 3, j);
        return 0;
      }
      v.n_sym++;
    } else if (op == 0x7F) {
      /* LEAF_MINK_K3 */
      if (!check_mink_k3_exact(cur.polys, cs->k, cs->D0)) {
        if (!quiet) fprintf(stderr, "FAIL[c%d]: LEAF_MINK_K3 failed at byte %zu\n", cs->id, v.pos - 1);
        return 0;
      }
      v.n_mink++;
    } else {
      /* LEAF_WIDTH */
      if (v.pos >= v.len) return 0;
      int s = (op & 0x40) ? 1 : -1;
      int tid = op & 0x3F;
      int ui = v.buf[v.pos++];
      if (tid >= v.n_triples || ui >= v.n_U) {
        if (!quiet) fprintf(stderr, "FAIL[c%d]: LEAF_WIDTH bad tid=%d ui=%d\n", cs->id, tid, ui);
        return 0;
      }
      int a = v.triple_map[tid][0], b = v.triple_map[tid][1], d = v.triple_map[tid][2];
      if (!check_width_exact(&cur.polys[a], &cur.polys[b], &cur.polys[d], cs->D0, v.Wp, v.Wq, v.U[ui], s)) {
        if (!quiet) fprintf(stderr, "FAIL[c%d]: LEAF_WIDTH failed at byte %zu\n", cs->id, v.pos - 2);
        return 0;
      }
      v.n_w++;
    }
  }

  if (v.pos != v.len) {
    if (!quiet) fprintf(stderr, "FAIL[c%d]: trailing bytes (%zu unread)\n", cs->id, v.len - v.pos);
    return 0;
  }
  if (out_v) *out_v = v;
  return 1;
}

static uint8_t *load_cert_file(const char *dir, int cid, size_t *out_len) {
  char path[512];
  snprintf(path, sizeof(path), "%s/cert_c%02d.bin", dir, cid);
  FILE *fp = fopen(path, "rb");
  int is_pipe = 0;
  if (!fp) {
    char cmd[600];
    snprintf(path, sizeof(path), "%s/cert_c%02d.bin.xz", dir, cid);
    FILE *probe = fopen(path, "rb");
    if (probe) {
      fclose(probe);
      snprintf(cmd, sizeof(cmd), "xz -dc '%s'", path);
      fp = popen(cmd, "r");
      is_pipe = 1;
    } else {
      snprintf(path, sizeof(path), "%s/cert_c%02d.bin.gz", dir, cid);
      probe = fopen(path, "rb");
      if (probe) {
        fclose(probe);
        snprintf(cmd, sizeof(cmd), "gzip -dc '%s'", path);
        fp = popen(cmd, "r");
        is_pipe = 1;
      }
    }
  }
  if (!fp) { fprintf(stderr, "Cannot open cert for Class %d in %s\n", cid, dir); return NULL; }
  size_t cap = 1 << 20, len = 0;
  uint8_t *buf = (uint8_t *)malloc(cap);
  for (;;) {
    if (len + (1 << 16) > cap) { cap *= 2; buf = (uint8_t *)realloc(buf, cap); }
    size_t n = fread(buf + len, 1, cap - len, fp);
    len += n;
    if (n == 0) break;
  }
  if (is_pipe) pclose(fp); else fclose(fp);
  *out_len = len;
  return buf;
}

static int run_negative_self_tests(const ClassSpec *cs1, const uint8_t *buf1, size_t len1,
                                   const ClassSpec *cs4, const uint8_t *buf4, size_t len4,
                                   int64_t Wp, int64_t Wq) {
  int passed = 0;
  /* Helper to clone buffer */
  size_t hdr1 = 20 + (size_t)(buf1[9] + buf1[10]) * 3;
  size_t hdr4 = 20 + (size_t)(buf4[9] + buf4[10]) * 3;

  /* 1. Corrupt magic */
  { uint8_t *b = malloc(len1); memcpy(b, buf1, len1); b[0] = 'X';
    if (!verify_buffer(cs1, b, len1, Wp, Wq, NULL, 1)) passed++; free(b); }
  /* 2. Zero vector in U */
  { uint8_t *b = malloc(len1); memcpy(b, buf1, len1); b[20] = b[21] = b[22] = 0;
    if (!verify_buffer(cs1, b, len1, Wp, Wq, NULL, 1)) passed++; free(b); }
  /* 3. Put S[0] into Z_adm */
  { uint8_t *b = malloc(len1); memcpy(b, buf1, len1);
    size_t zoff = 20 + (size_t)buf1[9] * 3;
    b[zoff] = (uint8_t)(int8_t)cs1->S[0].x; b[zoff+1] = (uint8_t)(int8_t)cs1->S[0].y; b[zoff+2] = (uint8_t)(int8_t)cs1->S[0].z;
    if (!verify_buffer(cs1, b, len1, Wp, Wq, NULL, 1)) passed++; free(b); }
  /* 4. Truncate last byte */
  { if (!verify_buffer(cs1, buf1, len1 - 1, Wp, Wq, NULL, 1)) passed++; }
  /* 5. Append 1 trailing garbage byte */
  { uint8_t *b = malloc(len1 + 1); memcpy(b, buf1, len1); b[len1] = 0x7F;
    if (!verify_buffer(cs1, b, len1 + 1, Wp, Wq, NULL, 1)) passed++; free(b); }
  /* 6. Flip s sign bit on first LEAF_WIDTH in c1 */
  { uint8_t *b = malloc(len1); memcpy(b, buf1, len1);
    for (size_t p = hdr1; p < len1; ++p) {
      if (b[p] >= 0x80) { b[p] ^= 0x40; break; }
      else if (b[p] == 0x7E) p += 2;
    }
    if (!verify_buffer(cs1, b, len1, Wp, Wq, NULL, 1)) passed++; free(b); }
  /* 7. Corrupt first LEAF_ADM z_idx in c1 to out-of-range */
  { uint8_t *b = malloc(len1); memcpy(b, buf1, len1);
    for (size_t p = hdr1; p < len1; ++p) {
      if (b[p] >= 0x40 && b[p] < 0x7E) { b[p] = 0x7D; break; }
      else if (b[p] >= 0x80) p += 1;
      else if (b[p] == 0x7E) p += 2;
    }
    if (!verify_buffer(cs1, b, len1, Wp, Wq, NULL, 1)) passed++; free(b); }
  /* 8. Corrupt first LEAF_SYM_PSI j in c4 to sym_face */
  { uint8_t *b = malloc(len4); memcpy(b, buf4, len4);
    for (size_t p = hdr4; p < len4; ++p) {
      if (b[p] == 0x7E) { b[p + 1] = (uint8_t)cs4->sym_face; break; }
      else if (b[p] >= 0x80) p += 1;
    }
    if (!verify_buffer(cs4, b, len4, Wp, Wq, NULL, 1)) passed++; free(b); }
  /* 9. Corrupt first LEAF_SYM_PSI sig_mask in c4 by flipping all bits */
  { uint8_t *b = malloc(len4); memcpy(b, buf4, len4);
    for (size_t p = hdr4; p < len4; ++p) {
      if (b[p] == 0x7E) { b[p + 2] ^= 0xFF; break; }
      else if (b[p] >= 0x80) p += 1;
    }
    if (!verify_buffer(cs4, b, len4, Wp, Wq, NULL, 1)) passed++; free(b); }
  /* 10. Claim tighter Wp/Wq = (100/100) */
  { uint8_t *b = malloc(len1); memcpy(b, buf1, len1);
    int32_t badW = 100; memcpy(b + 12, &badW, 4);
    if (!verify_buffer(cs1, b, len1, 100, Wq, NULL, 1)) passed++; free(b); }

  printf("Negative-control tamper tests: %d/10 REJECTED (expected 10/10)\n", passed);
  return passed == 10;
}

int main(int argc, char **argv) {
  if (argc < 7) {
    fprintf(stderr, "Usage: %s <spec.txt> <cert_dir> <Wp> <Wq> <Bp> <Bq> [--self-test]\n", argv[0]);
    return 2;
  }
  const char *spec_path = argv[1];
  const char *cert_dir = argv[2];
  int64_t Wp = atoll(argv[3]), Wq = atoll(argv[4]);
  int64_t Bp = atoll(argv[5]), Bq = atoll(argv[6]);
  int do_selftest = (argc >= 8 && strcmp(argv[7], "--self-test") == 0);

  /* 1. Exact zero-float check of 1 + 2/sqrt(3) + Wp/(2*Wq) < Bp/Bq */
  i128 lhs_num = (i128)2 * Bp * Wq - (i128)2 * Bq * Wq - (i128)Bq * Wp;
  i128 rhs_den = (i128)2 * Bq * Wq;
  if (lhs_num <= 0 || (i128)3 * lhs_num * lhs_num <= (i128)4 * rhs_den * rhs_den) {
    fprintf(stderr, "FATAL: Exact rational bound 1 + 2/sqrt(3) + %lld/(2*%lld) < %lld/%lld FAILS!\n",
            (long long)Wp, (long long)Wq, (long long)Bp, (long long)Bq);
    return 1;
  }
  printf("[OK] Exact integer inequality: 3*(2*Bp*Wq - 2*Bq*Wq - Bq*Wp)^2 > 4*(2*Bq*Wq)^2  =>  1 + 2/sqrt(3) + %lld/(2*%lld) < %lld/%lld\n",
         (long long)Wp, (long long)Wq, (long long)Bp, (long long)Bq);

  /* 2. Load and independently verify all 15 class specs, GL(3,Z) matrices, and face areas */
  ClassSpec specs[15];
  if (!load_specs(spec_path, specs)) {
    fprintf(stderr, "FATAL: Failed to load/verify %s\n", spec_path);
    return 1;
  }
  printf("[OK] Loaded and verified all 15 GL(3,Z) class specs, stabilizer groups, orbit cosets, and fundamental domain areas!\n");

  /* 3. Verify all 15 proof certificates in exact __int128 */
  uint64_t tot_nodes = 0, tot_splits = 0, tot_w = 0, tot_adm = 0, tot_sym = 0, tot_mink = 0;
  uint8_t *save_b1 = NULL, *save_b4 = NULL;
  size_t save_l1 = 0, save_l4 = 0;
  for (int ci = 0; ci < 15; ++ci) {
    size_t len = 0;
    uint8_t *buf = load_cert_file(cert_dir, ci + 1, &len);
    if (!buf) return 1;
    Verifier v;
    int ok = verify_buffer(&specs[ci], buf, len, Wp, Wq, &v, 0);
    if (!ok) {
      fprintf(stderr, "FATAL: Class %d FAILED verification!\n", ci + 1);
      free(buf);
      return 1;
    }
    printf("  [VERIFIED] Class %2d (k=%d, D=%d, sym=%2dx): nodes=%10llu (splits=%llu, w=%llu, adm=%llu, sym=%llu, mink=%llu, maxD=%d)\n",
           ci + 1, specs[ci].k, specs[ci].dmax, specs[ci].n_stab * specs[ci].n_orb,
           (unsigned long long)v.n_nodes, (unsigned long long)v.n_splits,
           (unsigned long long)v.n_w, (unsigned long long)v.n_adm,
           (unsigned long long)v.n_sym, (unsigned long long)v.n_mink, v.max_depth);
    fflush(stdout);
    tot_nodes += v.n_nodes; tot_splits += v.n_splits;
    tot_w += v.n_w; tot_adm += v.n_adm; tot_sym += v.n_sym; tot_mink += v.n_mink;
    if (do_selftest && ci == 0) { save_b1 = buf; save_l1 = len; }
    else if (do_selftest && ci == 3) { save_b4 = buf; save_l4 = len; }
    else free(buf);
  }

  printf("=== ALL 15/15 CLASSES 100%% VERIFIED (ZERO FLOATS) ===\n");
  printf("Total nodes=%llu (splits=%llu, width=%llu, adm=%llu, sym_psi=%llu, mink_k3=%llu)\n",
         (unsigned long long)tot_nodes, (unsigned long long)tot_splits,
         (unsigned long long)tot_w, (unsigned long long)tot_adm,
         (unsigned long long)tot_sym, (unsigned long long)tot_mink);
  printf("CERTIFIED THEOREM: Flt_0(3) <= %lld/%lld  ==>  Flt(3) < %lld/%lld\n",
         (long long)Wp, (long long)Wq, (long long)Bp, (long long)Bq);

  if (do_selftest) {
    int st_ok = run_negative_self_tests(&specs[0], save_b1, save_l1, &specs[3], save_b4, save_l4, Wp, Wq);
    free(save_b1); free(save_b4);
    if (!st_ok) return 1;
  }
  return 0;
}
