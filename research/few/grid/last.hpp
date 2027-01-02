#pragma once
/* Last moves: predecessors of one position and the test that a set of positions has none. */
#include "masks.hpp"
// pre-states of (D,w,b), last mover c; cb(D',w',b')
template <class G> static void pres(const D_ &D, int w, int b, int c, G cb) {
  u64 o = occ(D);
  u64 kk = 1ull << w | 1ull << b;
  int f = c ? -8 : 8;
  int kp = c ? b : w, op = c ? w : b;
  auto legal = [&](const D_ &E, int w2, int b2, int mode = 2) {
    if (sealedD(E)) return;
    for (auto &m : E)
      if (m.s == w2 || m.s == b2) return;
    if (!FAR.has(w2, b2)) return; // other king not attacked by c
    if (chkset(E, c, 0).has(w2, b2)) return;
    cb(E, w2, b2, mode);
  };
  for (int z = 0; z < 64; z++)
    if (KA[kp] >> z & 1 && !(o >> z & 1) && z != op)
      for (int v = -1; v < 5; v++) {
        D_ E = D;
        if (v == 0 && (kp < 8 || kp > 55)) continue;
        if (v >= 0) E.push_back({1 - c, v, kp});
        legal(E, c ? w : z, c ? z : b);
      }
  for (int i = 0; i < (int)D.size(); i++)
    if (D[i].c == c)
      for (int cap = 0; cap < 2; cap++) {
        asrc(D, i, c, cap, [&](int x, int k0, u64 path) {
          if ((path | 1ull << x) & kk) return;
          for (int v = cap ? 0 : -1; v < (cap ? 5 : 0); v++) {
            if (v == 0 && (D[i].s < 8 || D[i].s > 55)) continue;
            D_ E = repl(D, i, {c, k0, x});
            if (v >= 0) E.push_back({1 - c, v, D[i].s});
            legal(E, w, b);
          }
        });
        int y = D[i].s;
        if (cap && D[i].k == 0 && (y >> 3) == (c ? 2 : 5)) {
          for (int dx = -1; dx <= 1; dx += 2) {
            int q = (y & 7) + dx;
            if (q < 0 || q > 7) continue;
            int x = y - f + dx;
            u64 need = 1ull << x | 1ull << (y - f) | 1ull << (y + f);
            if (need & (o | kk)) continue;
            D_ E = repl(D, i, {c, 0, x});
            E.push_back({1 - c, 0, y - f});
            if (chkset(E, c, 0).has(w, b)) continue;
            E.back().s = y + f;
            if (chkset(E, 1 - c, 0).has(w, b)) continue;
            cb(E, w, b, 4);
          }
        }
      }
  for (int i = 0; i < (int)D.size(); i++)
    if (D[i].c == c && D[i].k == 3) {
      int base = c ? 56 : 0;
      for (int sh = 0; sh < 2; sh++) {
        int rk = base + (sh ? 5 : 3), kg = base + (sh ? 6 : 2), h = base + (sh ? 7 : 0);
        if (D[i].s != rk || kp != kg) continue;
        u64 need = 1ull << (base + 4) | 1ull << h | (sh ? 0 : 1ull << (base + 1));
        if (need & (o | kk)) continue;
        D_ E = repl(D, i, {c, 3, h});
        {
          int w2 = c ? w : base + 4, b2 = c ? base + 4 : b;
          u64 oc = occ(E) | 1ull << w2 | 1ull << b2;
          bool at = false;
          for (auto &m : E)
            if (m.c != c) {
              if (m.k == 0 ? (PA[m.c][m.s] >> rk & 1) : (geo(m.k, m.s, rk) && !(BT[m.s][rk] & oc))) at = true;
            }
          if (at) continue;
        }
        legal(E, c ? w : base + 4, c ? base + 4 : b);
      }
    }
}
static bool dead(const D_ &D, int w, int b, int c, int dep) {
  bool al = false;
  pres(D, w, b, c, [&](const D_ &E, int w2, int b2, int mode) {
    if (al) return;
    if (dep <= 1 || mode == 4) {
      if (upper(E, mode == 4 ? c : 1 - c, 2).has(w2, b2)) al = true;
    } else if (!dead(E, w2, b2, 1 - c, dep - 1))
      al = true;
  });
  return !al;
}
// mirror of the Lean functions
static long CAND = 0, ATT = 0;
#pragma omp threadprivate(CAND, ATT)
static u64 sqsU(const D_ &D) { return occ(D); }
static M lineM(int c, int z) {
  M x = ZERO;
  if (c == 0)
    for (int b = 0; b < 64; b++) x.r[b] = 1ull << z;
  else
    x.r[z] = ~0ull;
  return x;
}
static bool silent(int c, u64 L, const D_ &A, M Z) {
  for (auto &m : A) {
    if (!Z.any()) return true;
    if (m.c == c) {
      ATT++;
      Z = Z - chk(m, L & ~(1ull << m.s));
    }
  }
  return !Z.any();
}
static bool ukq(int c, const std::vector<M> &A, size_t i, M F, M Z) {
  if (!Z.any()) return true;
  if (i == A.size()) return !(Z & spread(c, F)).any();
  return ukq(c, A, i + 1, F, Z - A[i]) && ukq(c, A, i + 1, F - A[i], Z);
}
struct Og {
  int x, kk, code;
};
static std::vector<Og> origins(int c, int k, int y) {
  std::vector<Og> o;
  if (y == RS) return o;
  int f = c ? -8 : 8;
  if (k) {
    if (k == 1) {
      for (int x = 0; x < 64; x++)
        if (KN[y] >> x & 1) o.push_back({x, k, 0});
    } else
      for (int x = 0; x < 64; x++)
        if (geo(k, x, y)) o.push_back({x, k, 0});
  }
  if (k == 0 && (y >> 3) == (c ? 4 : 3)) o.push_back({y - 2 * f, 0, 2});
  if (k == 0 || (y >> 3) == (c ? 0 : 7)) {
    int x = y - f;
    if (x >= 8 && x < 56) o.push_back({x, 0, 1});
    for (int dx = -1; dx <= 1; dx += 2) {
      int q = (y & 7) + dx;
      if (q < 0 || q > 7) continue;
      int x = y - f + dx;
      if (x >= 8 && x < 56) o.push_back({x, 0, 3});
    }
  }
  return o;
}
static D_ consD(Mn m, const D_ &R) {
  D_ E{m};
  E.insert(E.end(), R.begin(), R.end());
  return E;
}
static D_ rest(const D_ &D, int i) {
  D_ R = D;
  R.erase(R.begin() + i);
  return R;
}
static bool besideD(int c, int y, const D_ &R) {
  for (auto &m : R)
    if (m.c != c && m.k == 0 && (m.s >> 3) == (y >> 3) && abs(m.s - y) == 1) return true;
  return false;
}
static u64 path(const Og &o, int y) { return o.kk == 1 ? 0 : BT[o.x][y]; }
static M shiftK(int c, int from, int to, const M &Z) {
  M x = ZERO;
  if (c == 0) {
    for (int b = 0; b < 64; b++)
      if (Z.r[b] >> from & 1) x.r[b] = 1ull << to;
  } else
    x.r[to] = Z.r[from];
  return x & FAR;
}
static bool quiet(const D_ &D, int c, bool any, const M &Z) {
  if (!Z.any() || sealedD(D)) return true;
  std::vector<M> A;
  for (auto &m : D)
    if (m.c == c) A.push_back(chk(m, occ(D) & ~(1ull << m.s)));
  if (!ukq(c, A, 0, freeM(D), Z)) return false;
  for (int i = 0; i < (int)D.size(); i++)
    if (D[i].c == c) {
      int y = D[i].s, k = D[i].k;
      D_ R = rest(D, i);
      u64 o = occ(R);
      for (auto &g : origins(c, k, y)) {
        u64 p = path(g, y) | 1ull << g.x;
        if (p & o) continue;
        if (g.code == 2 && !any && besideD(c, y, R)) continue;
        D_ E = consD({c, g.kk, g.x}, R);
        if (sealedD(E)) continue;
        CAND++;
        if (!silent(c, o | 1ull << g.x | ((g.code == 0 || g.code == 3) ? 1ull << y : 0), E, Z - exU(p)))
          return false;
      }
      if (k == 0 && (y >> 3) == (c ? 2 : 5)) {
        int f = c ? -8 : 8;
        for (int dx = -1; dx <= 1; dx += 2) {
          int q = (y & 7) + dx;
          if (q < 0 || q > 7) continue;
          int x = y - f + dx;
          u64 p = 1ull << x | 1ull << (y - f) | 1ull << (y + f);
          if (p & o) continue;
          CAND++;
          if (!silent(c, o | 1ull << x | 1ull << (y - f), consD({c, 0, x}, R), Z - exU(p))) return false;
        }
      }
      if (k == 3) {
        int base = c ? 56 : 0;
        for (int sh = 0; sh < 2; sh++) {
          int rk = base + (sh ? 5 : 3), kg = base + (sh ? 6 : 2), h = base + (sh ? 7 : 0);
          if (y != rk || o >> h & 1 || o >> (base + 4) & 1) continue;
          M Y = shiftK(c, kg, base + 4, Z) - exU(1ull << h);
          if (!silent(c, o | 1ull << h, consD({c, 3, h}, R), Y)) return false;
        }
      }
    }
  return true;
}
