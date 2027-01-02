#pragma once
/* Rows of one list of men, base claims with four men and short chains of moves back to a claim. */
#include "last.hpp"
#include <unordered_map>
#include <unordered_set>
typedef uint32_t u32;
static int CB[10][10][10];
static std::vector<std::array<int, 3>> cmb;
static std::vector<uint8_t> lvl, lv2;
static bool ltm(const Mn &a, const Mn &b) {
  int x = a.kind() * 64 + a.s, y = b.kind() * 64 + b.s;
  return x < y;
}
static u32 rk(D_ E) {
  std::sort(E.begin(), E.end(), ltm);
  return CB[E[0].kind()][E[1].kind()][E[2].kind()] * 262144u + E[0].s * 4096 + E[1].s * 64 + E[2].s;
}
static u32 r2(D_ E) {
  std::sort(E.begin(), E.end(), ltm);
  return (E[0].kind() * 10 + E[1].kind()) * 4096 + E[0].s * 64 + E[1].s;
}
struct Sd {
  int w, b, t;
};
static std::unordered_map<u32, std::vector<Sd>> sd3, sd2;
struct St {
  int i, x, kk, V;
}; // i=-1 king (x = capture square when V>=0)
struct Step {
  int o, q, x, k, V;
}; // 3 king, 4 take (x square,k kind), 5 man
struct Cert {
  int leaf;
  D_ E;
  int sw, sb;
  std::vector<Step> st;
}; // st from the row towards the leaf; leaf 1 claim 2 seed
struct Cd {
  Cert z;
  M m;
  int t;
  bool pref;
};
static std::unordered_map<u32, std::vector<Cd>> sdx;
struct Chain {
  D_ E;
  int sx = 0;
  int seed;
  int sw, sb;
  std::vector<St> st;
  M m;
};
static bool bes(const D_ &D, int i, int c) {
  for (auto &m : D)
    if (m.c != c && m.k == 0 && (m.s >> 3) == (D[i].s >> 3) && abs(m.s - D[i].s) == 1) return true;
  return false;
}
static M allowM(const D_ &D, int t) { return freeM(D) - chkset(D, t, 0); }
static bool avail(const D_ &E) { return E.size() == 2 ? lv2[r2(E)] != 0 : lvl[rk(E)] != 0; }
static bool pawnbad(const D_ &E) {
  for (auto &m : E)
    if (!pawnok(m)) return true;
  return false;
}
struct PS {
  D_ E;
  int w, b;
  St s;
};
// predecessors (last mover c) usable in a certificate
static void preds(const D_ &D, int w, int b, int c, std::vector<PS> &out) {
  out.clear();
  u64 o = occ(D), kk = 1ull << w | 1ull << b;
  int kp = c ? b : w;
  bool cap = D.size() < 3;
  auto ok = [&](const D_ &E, int w2, int b2, St s) {
    if (pawnbad(E) || sealedD(E)) return;
    if (occ(E) & (1ull << w2 | 1ull << b2)) return;
    if (!FAR.has(w2, b2)) return;
    if (chkset(E, c, 0).has(w2, b2)) return;
    out.push_back({E, w2, b2, s});
  };
  for (int z = 0; z < 64; z++)
    if (KA[kp] >> z & 1 && !(o >> z & 1) && z != (c ? w : b))
      for (int v = -1; v < (cap ? 5 : 0); v++) {
        D_ E = D;
        if (v >= 0) E.push_back({1 - c, v, kp});
        ok(E, c ? w : z, c ? z : b, {-1, v < 0 ? 0 : kp, 0, v});
      }
  for (int i = 0; i < (int)D.size(); i++)
    if (D[i].c == c)
      for (int cp = 0; cp < (cap ? 2 : 1); cp++)
        asrc(D, i, c, cp, [&](int x, int k0, u64 path) {
          if ((path | 1ull << x) & kk) return;
          if (!cp && k0 == 0 && D[i].k == 0 && abs(x - D[i].s) == 16 && bes(D, i, c)) return;
          for (int v = cp ? 0 : -1; v < (cp ? 5 : 0); v++) {
            D_ E = repl(D, i, {c, k0, x});
            if (v >= 0) E.push_back({1 - c, v, D[i].s});
            ok(E, w, b, {i, x, k0, v});
          }
        });
}
static u64 skey(const D_ &E, int w, int b, int c) {
  D_ F = E;
  std::sort(F.begin(), F.end(), ltm);
  u64 k = F.size();
  for (auto &m : F) k = k * 640 + m.kind() * 64 + m.s;
  return ((k * 64 + w) * 64 + b) * 2 + c;
}
static int seedat(const D_ &E, int w, int b, int t) {
  auto &S = E.size() == 2 ? sd2 : sd3;
  auto it = S.find(E.size() == 2 ? r2(E) : rk(E));
  if (it != S.end())
    for (auto &s : it->second)
      if (s.w == w && s.b == b && s.t == t) return 1;
  return 0;
}
// mask of one step: from mask m on E (c to move) to D
static int sixat(const D_ &E, int w, int b, int t) {
  if (E.size() != 3) return -1;
  auto it = sdx.find(rk(E));
  if (it != sdx.end())
    for (size_t i = 0; i < it->second.size(); i++)
      if (it->second[i].t == t && it->second[i].m.has(w, b)) return i;
  return -1;
}
static M stepM(const D_ &D, int c, const St &s, const M &m) {
  M A = allowM(D, 1 - c);
  if (s.i < 0) {
    M y = spread(c, m) & A;
    if (s.V >= 0) y = y & colw(c, s.x);
    return y;
  }
  u64 p = s.kk == 1 || (s.kk != D[s.i].k) ? 0 : BT[s.x][D[s.i].s];
  if (s.V >= 0 && s.kk == 0) p = 0;
  return (m - exU(p)) & A;
}
static bool chain(const D_ &D, int w, int b, int c, Chain &ch,
                  int maxd) { // state with 1-c to move, last mover c
  if (seedat(D, w, b, 1 - c)) {
    ch.E = D;
    ch.seed = 1;
    ch.sw = w;
    ch.sb = b;
    ch.st.clear();
    ch.m = ZERO;
    ch.m.r[b] = 1ull << w;
    return true;
  }
  struct N {
    PS p;
    int par;
    int c;
    int d;
  };
  std::vector<N> q;
  std::unordered_set<u64> seen;
  std::vector<PS> ps;
  q.push_back({{D, w, b, {}}, -1, c, 0});
  int best = -1, bs = 0;
  for (size_t h = 0; h < q.size() && best < 0 && q.size() < (RC >= 0 ? 6000 : 60000); h++) {
    N n = q[h];
    if (n.d >= maxd) break;
    preds(n.p.E, n.p.w, n.p.b, n.c, ps);
    int bd = -1;
    for (auto &p : ps) {
      if (!seen.insert(skey(p.E, p.w, p.b, n.c)).second) continue;
      q.push_back({p, (int)h, 1 - n.c, n.d + 1}); // E with n.c to move
      bool f = avail(p.E) && Fm(p.E, n.c).has(p.w, p.b);
      if (f) {
        best = q.size() - 1;
        bs = 0;
        break;
      }
      if (bd < 0 && (seedat(p.E, p.w, p.b, n.c) || sixat(p.E, p.w, p.b, n.c) >= 0)) bd = q.size() - 1;
    }
    if (best < 0 && bd >= 0) {
      best = bd;
      bs = 1;
    }
  }
  if (best < 0) return false;
  ch.E = q[best].p.E;
  ch.seed = bs;
  if (bs && !seedat(q[best].p.E, q[best].p.w, q[best].p.b, 1 - q[best].c)) {
    ch.seed = 2;
    ch.sx = sixat(q[best].p.E, q[best].p.w, q[best].p.b, 1 - q[best].c);
  }
  ch.sw = q[best].p.w;
  ch.sb = q[best].p.b;
  ch.st.clear();
  int i = best;
  M m;
  if (bs) {
    m = ZERO;
    m.r[ch.sb] = 1ull << ch.sw;
  } else
    m = Fm(ch.E, 1 - q[best].c);
  while (q[i].par >= 0) {
    int p = q[i].par;
    ch.st.push_back(q[i].p.s);
    m = stepM(q[p].p.E, q[p].c, q[i].p.s, m);
    i = p;
  }
  ch.m = m;
  return m.has(w, b);
}
static std::vector<char> want;
static bool CAPB = false;
static void (*HOOK)(const D_ &, M *, M *) = nullptr;
static int base2(u32 r) {
  D_ D = {{int(r >> 12) / 10 / 5, int(r >> 12) / 10 % 5, int(r >> 6 & 63)},
          {int(r >> 12) % 10 / 5, int(r >> 12) % 10 % 5, int(r & 63)}};
  M F[2], L[2], A[2];
  for (int t = 0; t < 2; t++) {
    F[t] = Fm(D, t);
    L[t] = ZERO;
    A[t] = allowM(D, t);
  }
  auto it = sd2.find(r);
  if (it != sd2.end())
    for (auto &s : it->second) L[s.t].r[s.b] |= 1ull << s.w;
  for (int t = 0; t < 2; t++) {
    int c = !t;
    for (int i = 0; i < 2; i++)
      if (D[i].c == c)
        asrc(D, i, c, false, [&](int x, int kk, u64 path) {
          if (kk == 0 && D[i].k == 0 && abs(x - D[i].s) == 16 && bes(D, i, c)) return;
          D_ E = repl(D, i, {c, kk, x});
          if (sealedD(E) || !lv2[r2(E)] || lv2[r2(E)] == 255) return;
          L[t] = L[t] | ((Fm(E, c) - exU(path)) & A[t]);
        });
  }
  if (CAPB)
    for (int t = 0; t < 2; t++) {
      int c = !t;
      for (int v = 1; v <= 2; v++) {
        for (int i = 0; i < 2; i++)
          if (D[i].c == c)
            asrc(D, i, c, true, [&](int x, int kk, u64 path) {
              D_ E = repl(D, i, {c, kk, x});
              E.push_back({1 - c, v, D[i].s});
              if (lvl[rk(E)]) L[t] = L[t] | ((Fm(E, c) - exU(path)) & A[t]);
            });
        for (int z = 0; z < 64; z++) {
          D_ E = D;
          E.push_back({1 - c, v, z});
          if (lvl[rk(E)]) L[t] = L[t] | (spread(c, Fm(E, c)) & colw(c, z) & A[t]);
        }
      }
    }
  if (HOOK) HOOK(D, L, F);
  if (!L[0].any() && !L[1].any() && (F[0].any() || F[1].any())) return 0;
  for (;;) {
    bool ch = false;
    for (int t = 0; t < 2; t++) {
      M n = L[t] | (A[t] & spread(1 - t, L[1 - t]));
      if (!(n == L[t])) {
        L[t] = n;
        ch = true;
      }
    }
    if (!ch) break;
  }
  return !(F[0] - L[0]).any() && !(F[1] - L[1]).any();
}
