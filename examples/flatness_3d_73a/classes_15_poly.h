#pragma once
#include <cstdint>
#include <vector>

struct Vec3i { int64_t x, y, z; };
struct PolyI { Vec3i v[6]; uint8_t nv; uint8_t sh; };
struct ClassDefPoly {
  int id;
  int k;
  int dmax;
  int64_t D0;
  int sym_face;
  int stab_order;
  uint8_t orb_mask;   // bit j set iff face j is in Aut(+-S)-orbit of sym_face!
  int total_sym;
  std::vector<Vec3i> S;
  std::vector<PolyI> root_polys;
};

inline std::vector<ClassDefPoly> get_all_15_poly_classes() {
  std::vector<ClassDefPoly> out;
  {
    ClassDefPoly cd;
    cd.id = 1; cd.k = 3; cd.dmax = 1; cd.D0 = 1;
    cd.sym_face = 0; cd.stab_order = 8; cd.orb_mask = 7; cd.total_sym = 24;
    cd.S = {{1,0,0}, {0,1,0}, {0,0,1}};
    cd.root_polys.resize(3);
    cd.root_polys[0] = {{{1,-1,-1}, {1,0,-1}, {1,0,0}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[1] = {{{1,1,1}, {1,1,-1}, {-1,1,-1}, {-1,1,1}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{1,-1,1}, {1,1,1}, {-1,1,1}, {-1,-1,1}, {0,0,0}, {0,0,0}}, 4, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 2; cd.k = 3; cd.dmax = 2; cd.D0 = 2;
    cd.sym_face = 0; cd.stab_order = 8; cd.orb_mask = 7; cd.total_sym = 24;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,2}};
    cd.root_polys.resize(3);
    cd.root_polys[0] = {{{2,-2,1}, {2,-2,0}, {2,0,-1}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[1] = {{{2,2,-1}, {2,2,-3}, {-2,2,-1}, {-2,2,1}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{-2,-2,3}, {2,-2,1}, {2,2,-1}, {-2,2,1}, {0,0,0}, {0,0,0}}, 4, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 3; cd.k = 3; cd.dmax = 3; cd.D0 = 3;
    cd.sym_face = 0; cd.stab_order = 2; cd.orb_mask = 7; cd.total_sym = 6;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,3}};
    cd.root_polys.resize(3);
    cd.root_polys[0] = {{{3,-3,-1}, {3,3,-3}, {3,-3,1}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[1] = {{{3,3,-3}, {-3,3,-1}, {-3,3,1}, {3,3,-1}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{3,3,-1}, {-3,3,1}, {-3,-3,3}, {3,-3,1}, {0,0,0}, {0,0,0}}, 4, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 4; cd.k = 4; cd.dmax = 1; cd.D0 = 3;
    cd.sym_face = 0; cd.stab_order = 6; cd.orb_mask = 15; cd.total_sym = 24;
    cd.S = {{1,0,0}, {0,1,0}, {0,0,1}, {1,-1,-1}};
    cd.root_polys.resize(4);
    cd.root_polys[0] = {{{3,-3,3}, {3,0,0}, {3,1,1}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[1] = {{{3,3,3}, {3,3,-3}, {-3,3,-3}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[2] = {{{3,-3,3}, {3,3,3}, {-3,-3,3}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[3] = {{{3,-3,3}, {-3,-3,-3}, {3,3,-3}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 5; cd.k = 4; cd.dmax = 1; cd.D0 = 2;
    cd.sym_face = 2; cd.stab_order = 12; cd.orb_mask = 4; cd.total_sym = 12;
    cd.S = {{1,0,0}, {0,1,0}, {0,0,1}, {1,-1,0}};
    cd.root_polys.resize(4);
    cd.root_polys[0] = {{{2,0,-2}, {2,2,-2}, {2,2,2}, {2,0,2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[1] = {{{2,2,2}, {2,2,-2}, {0,2,-2}, {0,2,2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{-2,-2,2}, {-1,-2,2}, {0,0,2}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[3] = {{{0,-2,2}, {0,-2,-2}, {2,0,-2}, {2,0,2}, {0,0,0}, {0,0,0}}, 4, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 6; cd.k = 4; cd.dmax = 2; cd.D0 = 6;
    cd.sym_face = 3; cd.stab_order = 6; cd.orb_mask = 8; cd.total_sym = 6;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,2}, {1,1,1}};
    cd.root_polys.resize(4);
    cd.root_polys[0] = {{{6,6,-6}, {6,0,0}, {6,-6,3}, {6,-6,-3}, {6,6,-9}, {0,0,0}}, 5, 0};
    cd.root_polys[1] = {{{-6,6,-3}, {-6,6,3}, {0,6,0}, {6,6,-6}, {6,6,-9}, {0,0,0}}, 5, 0};
    cd.root_polys[2] = {{{6,-6,3}, {6,0,0}, {0,6,0}, {-6,6,3}, {-6,-6,9}, {0,0,0}}, 5, 0};
    cd.root_polys[3] = {{{0,6,0}, {3,3,0}, {4,4,-2}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 7; cd.k = 4; cd.dmax = 3; cd.D0 = 3;
    cd.sym_face = 2; cd.stab_order = 6; cd.orb_mask = 4; cd.total_sym = 6;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,3}, {1,-1,0}};
    cd.root_polys.resize(4);
    cd.root_polys[0] = {{{3,3,-1}, {3,0,0}, {3,0,-2}, {3,3,-3}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[1] = {{{3,3,-1}, {3,3,-3}, {0,3,-2}, {0,3,0}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{3,3,-1}, {0,3,0}, {0,0,1}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[3] = {{{3,0,-2}, {3,0,0}, {0,-3,2}, {0,-3,0}, {0,0,0}, {0,0,0}}, 4, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 8; cd.k = 4; cd.dmax = 3; cd.D0 = 6;
    cd.sym_face = 2; cd.stab_order = 2; cd.orb_mask = 4; cd.total_sym = 2;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,3}, {1,1,2}};
    cd.root_polys.resize(4);
    cd.root_polys[0] = {{{6,-6,-2}, {6,6,-6}, {6,6,-3}, {6,0,0}, {6,-6,2}, {0,0,0}}, 5, 0};
    cd.root_polys[1] = {{{6,6,-3}, {6,6,-6}, {-6,6,-2}, {-6,6,2}, {0,6,0}, {0,0,0}}, 5, 0};
    cd.root_polys[2] = {{{6,0,0}, {3,3,0}, {-6,-6,6}, {6,-6,2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[3] = {{{0,6,0}, {6,0,0}, {6,6,-3}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 9; cd.k = 5; cd.dmax = 1; cd.D0 = 2;
    cd.sym_face = 3; cd.stab_order = 8; cd.orb_mask = 8; cd.total_sym = 8;
    cd.S = {{1,0,0}, {0,1,0}, {0,0,1}, {1,-1,0}, {1,-1,-1}};
    cd.root_polys.resize(5);
    cd.root_polys[0] = {{{2,2,2}, {2,0,2}, {2,0,0}, {2,2,-2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[1] = {{{2,2,2}, {2,2,-2}, {0,2,-2}, {0,2,0}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{-2,-2,2}, {0,-2,2}, {2,0,2}, {2,2,2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[3] = {{{0,-2,0}, {1,-1,0}, {1,-1,1}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[4] = {{{2,2,-2}, {2,0,0}, {0,-2,0}, {-2,-2,-2}, {0,0,0}, {0,0,0}}, 4, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 10; cd.k = 5; cd.dmax = 2; cd.D0 = 2;
    cd.sym_face = 1; cd.stab_order = 4; cd.orb_mask = 2; cd.total_sym = 4;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,2}, {1,0,1}, {1,1,1}};
    cd.root_polys.resize(5);
    cd.root_polys[0] = {{{2,2,-2}, {2,0,0}, {2,-2,0}, {2,-2,-1}, {2,2,-3}, {0,0,0}}, 5, 0};
    cd.root_polys[1] = {{{-2,2,0}, {-2,2,1}, {0,2,-1}, {-1,2,-1}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{-2,2,1}, {-2,-2,3}, {0,-2,2}, {2,0,0}, {0,2,0}, {0,0,0}}, 5, 0};
    cd.root_polys[3] = {{{2,-2,0}, {2,0,0}, {0,-2,2}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[4] = {{{0,2,0}, {2,0,0}, {2,2,-2}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 11; cd.k = 5; cd.dmax = 3; cd.D0 = 6;
    cd.sym_face = 1; cd.stab_order = 2; cd.orb_mask = 2; cd.total_sym = 2;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,3}, {1,0,1}, {1,1,2}};
    cd.root_polys.resize(5);
    cd.root_polys[0] = {{{6,-6,-2}, {6,6,-6}, {6,6,-3}, {6,0,0}, {6,-6,0}, {0,0,0}}, 5, 0};
    cd.root_polys[1] = {{{-3,6,-3}, {-6,6,0}, {-6,6,2}, {6,6,-6}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{6,0,0}, {0,6,0}, {-6,6,2}, {-6,-6,6}, {3,-6,3}, {0,0,0}}, 5, 0};
    cd.root_polys[3] = {{{6,-6,0}, {6,0,0}, {3,-6,3}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[4] = {{{0,6,0}, {6,0,0}, {6,6,-3}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 12; cd.k = 6; cd.dmax = 1; cd.D0 = 2;
    cd.sym_face = 0; cd.stab_order = 4; cd.orb_mask = 63; cd.total_sym = 24;
    cd.S = {{1,0,0}, {0,1,0}, {0,0,1}, {1,0,-1}, {1,-1,0}, {1,-1,-1}};
    cd.root_polys.resize(6);
    cd.root_polys[0] = {{{2,0,2}, {2,0,0}, {2,1,1}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[1] = {{{2,2,0}, {0,2,-2}, {0,2,0}, {2,2,2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{0,-2,2}, {2,0,2}, {2,2,2}, {0,0,2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[3] = {{{2,0,0}, {0,0,-2}, {0,2,-2}, {2,2,0}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[4] = {{{0,-2,0}, {2,0,0}, {2,0,2}, {0,-2,2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[5] = {{{-2,-2,-2}, {0,0,-2}, {2,0,0}, {0,-2,0}, {0,0,0}, {0,0,0}}, 4, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 13; cd.k = 6; cd.dmax = 2; cd.D0 = 2;
    cd.sym_face = 0; cd.stab_order = 2; cd.orb_mask = 7; cd.total_sym = 6;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,2}, {0,1,1}, {1,0,1}, {1,1,1}};
    cd.root_polys.resize(6);
    cd.root_polys[0] = {{{2,0,0}, {2,-1,0}, {2,2,-3}, {2,2,-2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[1] = {{{0,2,-2}, {-2,2,0}, {0,2,0}, {2,2,-2}, {2,2,-3}, {0,0,0}}, 5, 0};
    cd.root_polys[2] = {{{2,0,0}, {0,2,0}, {-2,0,2}, {-2,-2,3}, {0,-2,2}, {0,0,0}}, 5, 0};
    cd.root_polys[3] = {{{-2,2,0}, {-2,0,2}, {0,2,0}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[4] = {{{2,-2,0}, {2,0,0}, {0,-2,2}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[5] = {{{0,2,0}, {2,0,0}, {2,2,-2}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 14; cd.k = 6; cd.dmax = 3; cd.D0 = 2;
    cd.sym_face = 0; cd.stab_order = 2; cd.orb_mask = 7; cd.total_sym = 6;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,3}, {0,1,1}, {1,0,1}, {1,1,2}};
    cd.root_polys.resize(6);
    cd.root_polys[0] = {{{2,-1,-1}, {2,2,-2}, {2,-1,0}, {2,-2,0}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[1] = {{{-2,2,0}, {0,2,0}, {2,2,-1}, {2,2,-2}, {-1,2,-1}, {0,0,0}}, 5, 0};
    cd.root_polys[2] = {{{1,-2,1}, {2,0,0}, {0,2,0}, {-2,1,1}, {-2,-2,2}, {0,0,0}}, 5, 0};
    cd.root_polys[3] = {{{-2,2,0}, {-2,1,1}, {0,2,0}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[4] = {{{2,-2,0}, {2,0,0}, {1,-2,1}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[5] = {{{0,2,0}, {2,0,0}, {2,2,-1}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    out.push_back(std::move(cd));
  }
  {
    ClassDefPoly cd;
    cd.id = 15; cd.k = 7; cd.dmax = 2; cd.D0 = 2;
    cd.sym_face = 0; cd.stab_order = 8; cd.orb_mask = 7; cd.total_sym = 24;
    cd.S = {{1,0,0}, {0,1,0}, {1,1,2}, {0,0,1}, {0,1,1}, {1,0,1}, {1,1,1}};
    cd.root_polys.resize(7);
    cd.root_polys[0] = {{{2,0,-2}, {2,1,-2}, {2,0,-1}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[1] = {{{0,2,0}, {2,2,-2}, {0,2,-2}, {-2,2,0}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[2] = {{{0,-2,2}, {2,0,0}, {0,2,0}, {-2,0,2}, {0,0,0}, {0,0,0}}, 4, 0};
    cd.root_polys[3] = {{{-2,-2,2}, {0,-2,2}, {-2,0,2}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[4] = {{{-2,2,0}, {-2,0,2}, {0,2,0}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[5] = {{{2,-2,0}, {2,0,0}, {0,-2,2}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    cd.root_polys[6] = {{{0,2,0}, {2,0,0}, {2,2,-2}, {0,0,0}, {0,0,0}, {0,0,0}}, 3, 0};
    out.push_back(std::move(cd));
  }
  return out;
}
