/* The same plan for one castling right. Argument 0 to 3: wk, wq, bk, bq. The king and rook stay at
home, so a row is settled by shuffling a friendly man, and the rest by a search over positions.
Reads games_right.txt. Writes plan?.txt and ext?.txt (moves that continue a known game). */
#include <atomic>
#include <set>
#include <map>
#include <cmath>
#include "rows.hpp"
static D_ front(const D_ &D, int i) {
  D_ R{D[i]};
  for (int j = 0; j < (int)D.size(); j++)
    if (j != i) R.push_back(D[j]);
  return R;
}
static int fq(int n, int i) { return i == 0 ? 0 : i == 1 ? 1 : 3; }
static D_ applyS(const D_ &D, int c, const Step &s) { // c last mover
  if (s.o == 3) return D;
  if (s.o == 4) {
    D_ E{{1 - c, s.k, s.x}};
    E.insert(E.end(), D.begin(), D.end());
    return E;
  }
  int i = s.q == 0 ? 0 : s.q == 1 ? 1 : 2;
  D_ R = front(D, i);
  int y = R[0].s;
  R[0] = {c, s.k, s.x};
  if (s.V) {
    D_ E{{1 - c, s.V - 1, y}};
    E.insert(E.end(), R.begin(), R.end());
    return E;
  }
  return R;
}
static Step conv(const D_ &D, const St &s) {
  if (s.i < 0) return s.V < 0 ? Step{3, 0, 0, 0, 0} : Step{4, 0, s.x, s.V, 0};
  return {5, fq(D.size(), s.i), s.x, s.kk, s.V + 1};
}
static M stepS(const D_ &D, int c, const Step &s, const M &m) {
  M A = allowM(D, 1 - c);
  if (s.o < 5) {
    M y = spread(c, m) & A;
    if (s.o == 4) y = y & colw(c, s.x);
    return y;
  }
  int i = s.q == 0 ? 0 : s.q == 1 ? 1 : 2;
  u64 p = s.k != D[i].k || s.k == 1 || (s.k == 0 && s.V) ? 0 : BT[s.x][D[i].s];
  return (m - exU(p)) & A;
}
static M evalC(const D_ &D, int t, const Cert &z, size_t i = 0) {
  if (i == z.st.size()) {
    if (z.leaf == 1) return Fm(D, t);
    M m = ZERO;
    m.r[z.sb] = 1ull << z.sw;
    return m;
  }
  int c = 1 - t;
  return stepS(D, c, z.st[i], evalC(applyS(D, c, z.st[i]), c, z, i + 1));
}
static D_ leafD(D_ D, int t, const Cert &z) {
  for (auto &s : z.st) {
    D = applyS(D, 1 - t, s);
    t = 1 - t;
  }
  return D;
}
#include "search.hpp"
static std::vector<uint16_t> popu;
struct RowP {
  D_ D;
  int n;
  std::vector<Cert> c[2];
  std::vector<int> dead[2];
  int lv, tot = 0;
};
static void growM(const M &u, const M &v, M &x, M &y) {
  x = x | (spread(1, y) & u);
  y = y | (spread(0, x) & v);
}
static bool sub(const M &a, const M &b) { return !(a - b).any(); }
static std::string wl(const D_ &D, const Cert &z, int t);
static std::unordered_map<std::string, int> dummy;
static const char *KN_ = "PNBRQpnbrq";
static void emitCert(FILE *o, const D_ &D, int t, const std::vector<Cert> &v) {
  fprintf(o, " %zu", [&] {
    size_t n = 0;
    for (auto &z : v) n += 1 + z.st.size();
    return n;
  }());
  for (auto &z : v) {
    D_ E = leafD(D, t, z);
    if (z.leaf == 1) {
      int q = 0;
      int n = E.size();
      static const int PM[6][3] = {{0, 1, 2}, {1, 0, 2}, {0, 2, 1}, {2, 0, 1}, {1, 2, 0}, {2, 1, 0}};
      for (q = 0; q < (n == 2 ? 2 : 6); q++) {
        D_ F;
        for (int j = 0; j < n; j++) F.push_back(E[n == 2 ? (q ? 1 - j : j) : PM[q][j]]);
        bool ok = true;
        for (int j = 0; j + 1 < n; j++)
          if (ltm(F[j + 1], F[j])) ok = false;
        if (ok) {
          fprintf(o, " C");
          for (auto &m : F) fputc(KN_[m.kind()], o);
          fprintf(o, ":%d", q);
          break;
        }
      }
    } else {
      int tt = z.st.size() % 2 ? 1 - t : t;
      fprintf(o, " S%d.%d.%d", z.sw, z.sb, tt);
      D_ F = E;
      std::sort(F.begin(), F.end(), [](const Mn &a, const Mn &b) { return a.s < b.s; });
      for (auto &m : F) fprintf(o, ".%d.%d", m.kind(), m.s);
    }
    for (int i = z.st.size() - 1; i >= 0; i--) {
      auto &s = z.st[i];
      if (s.o == 3)
        fprintf(o, " K");
      else if (s.o == 4)
        fprintf(o, " T%d.%d", s.x, s.k);
      else
        fprintf(o, " M%d.%d.%d.%d", s.q, s.x, s.k, s.V);
    }
  }
}
static void emitRow(FILE *o, char tag, const RowP &r) {
  long p = 0;
  for (int i = r.D.size() - 1; i >= 0; i--) p = p * 64 + r.D[i].s;
  fprintf(o, "%c ", tag);
  for (auto &m : r.D) fputc(KN_[m.kind()], o);
  fprintf(o, " %ld %d %d", p, r.lv, r.n);
  for (int t = 0; t < 2; t++) emitCert(o, r.D, t, r.c[t]);
  if (tag == 'F')
    for (int t = 0; t < 2; t++) {
      fprintf(o, " %zu", r.dead[t].size());
      for (int i : r.dead[t]) fprintf(o, " %d", i);
    }
  if (tag == 'F') fprintf(o, " %d", r.tot);
  fputc('\n', o);
}
// choose sources so that want (per side) is covered; cands in order of preference

static bool coverBase(const D_ &D, std::vector<Cd> &cs, RowP &r) {
  M F[2], A[2];
  for (int t = 0; t < 2; t++) {
    F[t] = Fm(D, t);
    A[t] = allowM(D, t);
  }
  auto rounds = [&](M x, M y, int mx) {
    for (int n = 0; n <= mx; n++) {
      if (sub(F[0], x) && sub(F[1], y)) return n;
      M a = x, b = y;
      growM(A[0], A[1], x, y);
      if (a == x && b == y) return -1;
    }
    return -1;
  };
  int bi = -1, bn = 99;
  for (int pass = 0; pass < 2 && bi < 0; pass++)
    for (size_t i = 0; i < cs.size(); i++)
      if (cs[i].pref == (pass == 0)) {
        int n = rounds(cs[i].t ? ZERO : cs[i].m, cs[i].t ? cs[i].m : ZERO, bn - 1);
        if (n >= 0 && n < bn) {
          bn = n;
          bi = i;
          if (n <= 2) break;
        }
      }
  r.D = D;
  r.c[0].clear();
  r.c[1].clear();
  if (!F[0].any() && !F[1].any()) {
    r.n = 0;
    return true;
  }
  if (bi >= 0) {
    r.n = bn;
    r.c[cs[bi].t].push_back(cs[bi].z);
    return true;
  }
  M L[2] = {ZERO, ZERO}, W[2] = {ZERO, ZERO};
  std::vector<char> us(cs.size(), 0);
  for (;;) {
    int b = -1;
    double bg = 0;
    for (size_t i = 0; i < cs.size(); i++)
      if (!us[i]) {
        int g = ((cs[i].m & F[cs[i].t]) - L[cs[i].t]).cnt();
        double v = g * (cs[i].pref ? 1.5 : 1.0);
        if (v > bg) {
          bg = v;
          b = i;
        }
      }
    if (b < 0) { // take anything new
      for (size_t i = 0; i < cs.size(); i++)
        if (!us[i] && (cs[i].m - L[cs[i].t]).any()) {
          b = i;
          break;
        }
      if (b < 0) return false;
    }
    us[b] = 1;
    W[cs[b].t] = W[cs[b].t] | cs[b].m;
    L[cs[b].t] = L[cs[b].t] | cs[b].m;
    r.c[cs[b].t].push_back(cs[b].z);
    M x = L[0], y = L[1];
    int n = rounds(W[0], W[1], 200);
    if (n >= 0) {
      r.n = n;
      return true;
    }
    for (int k = 0; k < 60; k++) {
      M a = x, c = y;
      growM(A[0], A[1], x, y);
      if (a == x && c == y) break;
    }
    L[0] = x;
    L[1] = y;
  }
}
// two-step sources for the holder to move: a move of the free side after a quiet move of a holder's man into
// a settled row
template <class G> static void gen2(const D_ &D, int ph, int mx, G g) {
  int c = 1 - RC;
  bool stop = false;
  auto second = [&](const Step &s1) {
    if (stop) return;
    D_ E = applyS(D, c, s1);
    if (pawnbad(E) || sealedD(E)) return;
    for (int j = 0; j < (int)E.size(); j++)
      if (E[j].c == RC)
        asrc(E, j, RC, false, [&](int x, int kk, u64) {
          if (stop) return;
          if (kk == 0 && E[j].k == 0 && abs(x - E[j].s) == 16 && bes(E, j, RC)) return;
          if (E.size() == 2 && D.size() == 2 && 0) return;
          Step s2{5, fq(E.size(), j), x, kk, 0};
          D_ H = applyS(E, RC, s2);
          if (sealedD(H) || !avail(H)) return;
          if (mx && H.size() == 3 && lvl[rk(H)] >= mx) return;
          if (mx && H.size() == 2 && lv2[r2(H)] >= mx) return;
          Cert z{1, H, 0, 0, {s1, s2}};
          if (!g(z)) stop = true;
        });
  };
  if (!ph) second({3, 0, 0, 0, 0});
  for (int i = 0; i < (int)D.size(); i++)
    if (D[i].c == c)
      asrc(D, i, c, ph, [&](int x, int kk, u64) {
        if (!ph && kk == 0 && D[i].k == 0 && abs(x - D[i].s) == 16 && bes(D, i, c)) return;
        for (int v = ph ? 1 : -1; v < (ph ? 5 : 0); v++) second({5, fq(D.size(), i), x, kk, v + 1});
      });
  if (ph)
    for (int z = 0; z < 64; z++) {
      bool o = z == K0;
      for (auto &m : D) o |= m.s == z;
      if (o) continue;
      for (int v = 1; v < 5; v++) second({4, 0, z, v, 0});
    }
}
// a rook that promoted with check: rook leaves the last rank, a man interposed, the pawn promoted, a quiet
// move into a settled row
template <class G> static void gen4(const D_ &D, G g) {
  int c = 1 - RC;
  bool stop = false;
  for (int i = 0; i < (int)D.size(); i++)
    if (D[i].c == c && D[i].k == 3)
      asrc(D, i, c, false, [&](int x, int kk, u64) {
        if (stop || kk != 3 || (x >> 3) != (RC ? 7 : 0)) return;
        Step a{5, fq(D.size(), i), x, 3, 0};
        D_ E = applyS(D, c, a);
        for (int j = 0; j < (int)E.size(); j++)
          if (E[j].c == RC)
            asrc(E, j, RC, false, [&](int x2, int k2, u64) {
              if (stop || !k2) return;
              Step b{5, fq(E.size(), j), x2, k2, 0};
              D_ H = applyS(E, RC, b);
              int ix = 0;
              for (int q = 0; q < (int)H.size(); q++)
                if (H[q].s == x) ix = q;
              for (int cp = 0; cp < 1; cp++)
                asrc(H, ix, c, cp, [&](int x3, int k3, u64) {
                  if (stop || k3) return;
                  Step d{5, fq(H.size(), ix), x3, 0, 0};
                  D_ I = applyS(H, c, d);
                  for (int j2 = 0; j2 < (int)I.size(); j2++)
                    if (I[j2].c == RC)
                      asrc(I, j2, RC, false, [&](int x4, int k4, u64) {
                        if (stop || !k4) return;
                        Step e{5, fq(I.size(), j2), x4, k4, 0};
                        D_ J = applyS(I, RC, e);
                        if (sealedD(J) || !avail(J)) return;
                        Cert z{1, J, 0, 0, {a, b, d, e}};
                        if (!g(z)) stop = true;
                      });
                });
            });
      });
}
static void hook(const D_ &D, M *L, M *F) {
  M A = allowM(D, RC);
  for (int ph = 0; ph < (CAPB ? 2 : 1); ph++)
    gen2(D, ph, 0, [&](const Cert &z) {
      L[RC] = L[RC] | (evalC(D, RC, z) & A);
      return (F[RC] - L[RC]).any();
    });
}
int main(int ac, char **av) {
  int FL = atoi(av[1]);
  RC = FL / 2;
  K0 = RC ? 60 : 4;
  RS = (int[]){7, 0, 63, 56}[FL];
  rwinit();
  HOOK = hook;
  for (int a = 0; a < 10; a++)
    for (int b = a; b < 10; b++)
      for (int c = b; c < 10; c++) {
        CB[a][b][c] = cmb.size();
        cmb.push_back({a, b, c});
      }
  lvl.assign(cmb.size() * 262144ull, 0);
  lv2.assign(409600, 0);
  struct S4 {
    D_ E;
    int w, b, t;
  };
  std::vector<S4> sx;
  std::unordered_map<u32, std::vector<Sd>> order3;
  {
    FILE *f = fopen("games_right.txt", "r");
    char ln[300], nm[30];
    while (fgets(ln, 300, f)) {
      int fl, ix, ply, w, b, t, n, q[10];
      int k = sscanf(ln, "%d %s %d %d %d %d %d %d %d %d %d %d %d %d %d %d", &fl, nm, &ix, &ply, &w, &b, &t,
                     &n, q, q + 1, q + 2, q + 3, q + 4, q + 5, q + 6, q + 7);
      (void)k;
      if (fl != FL) continue;
      D_ D;
      for (int i = 0; i < n; i++) D.push_back({q[2 * i] / 5, q[2 * i] % 5, q[2 * i + 1]});
      if (n == 2)
        sd2[r2(D)].push_back({w, b, t});
      else if (n == 3)
        sd3[rk(D)].push_back({w, b, t});
      else if (n == 4)
        sx.push_back({D, w, b, t});
    }
    fclose(f);
  }
  // captures from six men
  std::unordered_map<u32, std::vector<Cd>> dx;
  auto D2 = [&](u32 r) {
    return D_{{int(r >> 12) / 10 / 5, int(r >> 12) / 10 % 5, int(r >> 6 & 63)},
              {int(r >> 12) % 10 / 5, int(r >> 12) % 10 % 5, int(r & 63)}};
  };
  auto D3 = [&](u32 r) {
    auto &c = cmb[r >> 18];
    int p[3] = {int(r >> 12 & 63), int(r >> 6 & 63), int(r & 63)};
    D_ D;
    for (int i = 0; i < 3; i++) D.push_back({c[i] / 5, c[i] % 5, p[i]});
    return D;
  };
  std::vector<u32> all;
  for (int a = 0; a < 10; a++)
    for (int b = a; b < 10; b++)
      for (int s = 0; s < 64; s++)
        for (int d = (a == b ? s + 1 : 0); d < 64; d++) {
          if (s == d) continue;
          D_ D = {{a / 5, a % 5, s}, {b / 5, b % 5, d}};
          if (pawnbad(D)) continue;
          {
            bool rk_ = false;
            for (auto &m : D)
              if (m.c == RC && m.k == 3 && m.s == RS) rk_ = true;
            if (!rk_) continue;
          }
          all.push_back(r2(D));
        }
  std::vector<u32> a3;
  {
    int ru = RC * 5 + 3;
    for (int x = 0; x < 10; x++)
      for (int y = x; y < 10; y++)
        for (int s1 = 0; s1 < 64; s1++)
          for (int s2 = (x == y ? s1 + 1 : 0); s2 < 64; s2++) {
            if (s1 == s2 || s1 == RS || s2 == RS || s1 == K0 || s2 == K0) continue;
            D_ D = {{RC, 3, RS}, {x / 5, x % 5, s1}, {y / 5, y % 5, s2}};
            (void)ru;
            if (pawnbad(D)) continue;
            a3.push_back(rk(D));
          }
    std::sort(a3.begin(), a3.end());
    a3.erase(std::unique(a3.begin(), a3.end()), a3.end());
  }
  for (auto &q : sx)
    for (int j = 0; j < 4; j++)
      for (int i = 0; i < 4; i++)
        if (q.E[i].c == q.t && q.E[j].c != q.t && q.E[i].s != RS && q.E[j].s != RS && q.E[i].s != q.E[j].s) {
          D_ D;
          for (int k = 0; k < 4; k++)
            if (k != j) D.push_back(k == i ? Mn{q.t, q.E[i].k, q.E[j].s} : q.E[k]);
          if (pawnbad(D)) continue;
          std::sort(D.begin(), D.end(), ltm);
          int ix = 0;
          for (int k = 0; k < 3; k++)
            if (D[k].s == q.E[j].s) ix = k;
          bool ok = false;
          asrc(D, ix, q.t, true, [&](int x, int kk, u64) {
            if (x == q.E[i].s && kk == q.E[i].k) ok = true;
          });
          if (!ok) continue;
          Cert z{2, {}, q.w, q.b, {{5, fq(3, ix), q.E[i].s, q.E[i].k, q.E[j].k + 1}}};
          M m = evalC(D, 1 - q.t, z);
          if (m.any()) dx[rk(D)].push_back({z, m, 1 - q.t, false});
        }
  auto dxo = dx;
  {
    std::vector<std::pair<u32, Cd>> src;
    for (auto &x : sd3)
      for (auto &q : x.second) {
        D_ D = D3(x.first);
        Cert z{2, D, q.w, q.b, {}};
        src.push_back({x.first, {z, evalC(D, q.t, z), q.t, false}});
      }
    for (auto &x : dx)
      for (auto &q : x.second) src.push_back({x.first, q});
    int full = 0;
    size_t n0 = src.size();
    std::unordered_set<u32> fl;
    for (size_t h = 0; h < n0; h++) {
      auto &S = src[h];
      D_ D = D3(S.first);
      int best = -1;
      Cd bz;
      for (int e = 0; e < 2; e++)
        for (int i = 0; i < 3; i++)
          if (D[i].c == RC && D[i].s != RS && D[i].k)
            asrc(D, i, RC, false, [&](int b, int kk, u64) {
              if (!kk) return;
              int a = D[i].s;
              for (int n = 2; n <= 32; n += 2) {
                if (best >= 0 && (int)S.second.z.st.size() + 2 * n >= best)
                  break; // steps from the row back to the source, ending in the row D (e=0) or with the man
                         // on b (e=1)
                D_ R0 = D;
                if (e) R0[i].s = b;
                std::sort(R0.begin(), R0.end(), ltm);
                Cert z;
                z.leaf = S.second.z.leaf;
                z.sw = S.second.z.sw;
                z.sb = S.second.z.sb;
                D_ E = R0;
                int cur = e ? b : a;
                int cnt = e ? n - 1 : n;
                int cc = 1 - RC;
                for (int u = 0; u < cnt; u++) {
                  z.st.push_back({3, 0, 0, 0, 0});
                  int ix = 0;
                  for (int j = 0; j < 3; j++)
                    if (E[j].s == cur) ix = j;
                  int to = cur == a ? b : a;
                  Step s{5, fq(3, ix), to, kk, 0};
                  z.st.push_back(s);
                  E = applyS(E, RC, s);
                  cur = to;
                }
                if (S.second.t != RC) z.st.push_back({3, 0, 0, 0, 0});
                // the source's own steps refer to the sorted list: only sources without steps, or redo them
                // by square
                D_ Q = D;
                if (S.second.z.st.size()) {
                  Step s = S.second.z.st[0];
                  int i0 = s.q == 0 ? 0 : s.q == 1 ? 1 : 2;
                  int sq = D[i0].s;
                  int ix = 0;
                  for (int j = 0; j < 3; j++)
                    if (E[j].s == sq) ix = j;
                  s.q = fq(3, ix);
                  z.st.push_back(s);
                }
                M m = evalC(R0, RC, z);
                M f = Fm(R0, RC);
                if (!(f - m).any()) {
                  best = z.st.size();
                  bz = {z, m, RC, false};
                  bz.z.E = R0;
                  break;
                }
              }
            });
      if (best < 0) { // union of several shuffles that end in the same row
        std::vector<Cd> al;
        D_ R0 = D;
        for (int i = 0; i < 3; i++)
          if (D[i].c == RC && D[i].s != RS && D[i].k)
            asrc(D, i, RC, false, [&](int b, int kk, u64) {
              if (!kk) return;
              int a = D[i].s;
              for (int n = 4; n <= 24; n += 4) {
                Cert z;
                z.leaf = S.second.z.leaf;
                z.sw = S.second.z.sw;
                z.sb = S.second.z.sb;
                D_ E = R0;
                int cur = a;
                for (int u = 0; u < n; u++) {
                  z.st.push_back({3, 0, 0, 0, 0});
                  int ix = 0;
                  for (int j = 0; j < 3; j++)
                    if (E[j].s == cur) ix = j;
                  int to = cur == a ? b : a;
                  Step s{5, fq(3, ix), to, kk, 0};
                  z.st.push_back(s);
                  E = applyS(E, RC, s);
                  cur = to;
                }
                if (S.second.t != RC) z.st.push_back({3, 0, 0, 0, 0});
                if (S.second.z.st.size()) {
                  Step s = S.second.z.st[0];
                  int i0 = s.q == 0 ? 0 : s.q == 1 ? 1 : 2;
                  int sq = D[i0].s;
                  int ix = 0;
                  for (int j = 0; j < 3; j++)
                    if (E[j].s == sq) ix = j;
                  s.q = fq(3, ix);
                  z.st.push_back(s);
                }
                M m = evalC(R0, RC, z);
                if (m.any()) al.push_back({z, m, RC, false});
              }
            });
        M f = Fm(R0, RC), U = ZERO;
        std::vector<Cd> ch;
        for (;;) {
          int bi = -1, bg = 0;
          for (size_t i = 0; i < al.size(); i++) {
            int g = ((al[i].m & f) - U).cnt();
            if (g > bg) {
              bg = g;
              bi = i;
            }
          }
          if (bi < 0) break;
          U = U | al[bi].m;
          ch.push_back(al[bi]);
        }
        if (f.any() && !(f - U).any() && ch.size() < 12) {
          for (auto &z : ch) dx[S.first].push_back(z);
          fl.insert(S.first);
          full++;
        }
      }
      if (best >= 0) {
        full++;
        dx[rk(bz.z.E)].push_back(bz);
        fl.insert(rk(bz.z.E));
      }
    }
    printf("sources %zu with a full shuffle %d rows %zu\n", n0, full, fl.size());
    std::map<std::string, int> mc;
    for (u32 r : fl) {
      std::string z;
      for (int k : cmb[r >> 18]) z += "PNBRQpnbrq"[k];
      mc[z]++;
    }
    for (auto &x : mc) printf("%s %d ", x.first.c_str(), x.second);
    puts("");
  }
  std::unordered_map<u32, std::vector<Cd>> dx2;
  bool G4 = false;
  auto try3 = [&](u32 r) {
    D_ D = D3(r);
    M F[2], L[2], A[2];
    for (int t = 0; t < 2; t++) {
      F[t] = Fm(D, t);
      L[t] = ZERO;
      A[t] = allowM(D, t);
    }
    if (!F[0].any() && !F[1].any()) return 0;
    auto it = sd3.find(r);
    if (it != sd3.end())
      for (auto &s : it->second) L[s.t].r[s.b] |= 1ull << s.w;
    auto i2 = dx.find(r);
    if (i2 != dx.end())
      for (auto &z : i2->second) L[z.t] = L[z.t] | z.m;
    for (int t = 0; t < 2; t++) {
      int c = !t;
      for (int j = 0; j < 3; j++)
        if (D[j].c == c)
          asrc(D, j, c, false, [&](int x, int kk, u64 path) {
            if (kk == 0 && D[j].k == 0 && abs(x - D[j].s) == 16 && bes(D, j, c)) return;
            D_ E = repl(D, j, {c, kk, x});
            if (sealedD(E) || !lvl[rk(E)] || lvl[rk(E)] == 255) return;
            L[t] = L[t] | ((Fm(E, c) - exU(path)) & A[t]);
          });
    }
    auto gr = [&] {
      for (;;) {
        M a = L[0], b = L[1];
        growM(A[0], A[1], L[0], L[1]);
        if (a == L[0] && b == L[1]) break;
      }
      return !(F[RC] - L[RC]).any();
    };
    if (gr()) return 1;
    gen2(D, 0, 0, [&](const Cert &z) {
      L[RC] = L[RC] | (evalC(D, RC, z) & A[RC]);
      return (F[RC] - L[RC]).any();
    });
    if (gr()) return 1;
    if (G4 && !sd3.count(r) && !dx.count(r)) {
      std::vector<Cd> got;
      bool any = false;
      gen4(D, [&](const Cert &z) {
        M m = evalC(D, RC, z) & A[RC];
        if ((m - L[RC]).any()) {
          L[RC] = L[RC] | m;
          any = true;
          got.push_back({z, m, RC, false});
        }
        return (F[RC] - L[RC]).any();
      });
      if (any && gr()) {
#pragma omp critical
        dx2[r] = got;
        return 1;
      }
    }
    return 0;
  };
  for (int rd = 1; rd < 250; rd++) {
    std::vector<u32> nd;
#pragma omp parallel for schedule(dynamic, 256) num_threads(4)
    for (size_t i = 0; i < a3.size(); i++)
      if (!lvl[a3[i]] && try3(a3[i])) {
#pragma omp critical
        nd.push_back(a3[i]);
      }
    for (u32 r : nd) lvl[r] = rd;
    if (nd.empty()) {
      printf("closure rounds %d extra %zu\n", rd, dx2.size());
      fflush(stdout);
      if (G4) break;
      G4 = true;
    }
    if (G4 && rd % 4) G4 = G4;
  }
  {
    size_t d = 0, e = 0;
    for (u32 r : a3) {
      if (lvl[r])
        d++;
      else if (Fm(D3(r), RC).any())
        e++;
    }
    for (auto &x : dx2)
      for (auto &z : x.second) dx[x.first].push_back(z);
    printf("five-man rows %zu with base %zu without %zu\n", a3.size(), d, e);
    fflush(stdout);
    std::map<std::string, std::array<int, 2>> mc;
    for (u32 r : a3) {
      std::string z;
      for (int k : cmb[r >> 18]) z += "PNBRQpnbrq"[k];
      if (Fm(D3(r), RC).any()) mc[z][lvl[r] != 0]++;
    }
    for (auto &x : mc) printf("%s %d+ %d- ", x.first.c_str(), x.second[1], x.second[0]);
    puts("");
    if (ac > 2) return 0;
  }
  for (int rd = 1; rd < 200; rd++) {
    std::vector<u32> nd;
#pragma omp parallel num_threads(4)
    {
      std::vector<u32> my;
#pragma omp for schedule(dynamic, 64)
      for (size_t i = 0; i < all.size(); i++)
        if (!lv2[all[i]] && base2(all[i])) my.push_back(all[i]);
#pragma omp critical
      nd.insert(nd.end(), my.begin(), my.end());
    }
    for (u32 r : nd) lv2[r] = rd;
    if (nd.empty()) {
      if (CAPB) break;
      CAPB = true;
    }
  }
  static std::set<std::string> exts;
  static BF bf;
  bf.par.assign(BF::S6 + 100u * 524288u + 10 * 64 * 64 * 2, 0);
  {
    auto add = [&](D_ D, int w, int b, int t) {
      D_ X;
      for (auto &m : D)
        if (m.s != RS) X.push_back(m);
      bf.push(X, RC ? w : b, t, 1);
    };
    for (auto &x : sd2)
      for (auto &q : x.second) add(D2(x.first), q.w, q.b, q.t);
    for (auto &x : sd3)
      for (auto &q : x.second) add(D3(x.first), q.w, q.b, q.t);
    for (auto &q : sx) add(q.E, q.w, q.b, q.t);
    size_t n0 = bf.q.size();
    bf.run();
    printf("graph: seeds %zu states %zu\n", n0, bf.q.size());
    fflush(stdout);
  }
  std::atomic<long> plen{0}, pcnt{0};
  // final rows
  sdx = dxo;
  std::vector<RowP> fin(all.size());
  long total = 0, nsrc = 0;
#pragma omp parallel for schedule(dynamic, 16) num_threads(4) reduction(+ : total, nsrc)
  for (size_t q = 0; q < all.size(); q++) {
    u32 r = all[q];
    RowP &R = fin[q];
    R.D = D2(r);
    R.lv = 0;
    D_ &D = R.D;
    M X[2], L[2], A[2];
    for (int t = 0; t < 2; t++) {
      A[t] = allowM(D, t);
      X[t] = upper(D, !t) & A[t];
      L[t] = ZERO;
      if (lv2[r] && Fm(D, t).any()) {
        L[t] = Fm(D, t);
        R.c[t].push_back({1, D, 0, 0, {}});
      }
    }
    auto sw = [&]() {
      for (;;) {
        M a = L[0], b = L[1];
        growM(A[0], A[1], L[0], L[1]);
        if (a == L[0] && b == L[1]) break;
      }
    };
    sw();
    for (int ph = 0; ph < 2; ph++)
      for (int t = 0; t < 2; t++) {
        int c = !t;
        if (!(X[t] - L[t]).any()) continue;
        std::vector<Cd> cs;
        auto add = [&](Step s) {
          D_ E = applyS(D, c, s);
          if (sealedD(E) || !avail(E)) return;
          Cert z{1, E, 0, 0, {s}};
          cs.push_back({z, evalC(D, t, z), t, false});
        };
        for (int i = 0; i < 2; i++)
          if (D[i].c == c)
            asrc(D, i, c, ph, [&](int x, int kk, u64) {
              if (!ph && kk == 0 && D[i].k == 0 && abs(x - D[i].s) == 16 && bes(D, i, c)) return;
              for (int v = ph ? 1 : -1; v < (ph ? 3 : 0); v++) add({5, fq(2, i), x, kk, v + 1});
            });
        if (ph)
          for (int z = 0; z < 64; z++)
            if (((X[t] - L[t]) & colw(c, z)).any())
              for (int v = 1; v < 3; v++) {
                if (D[0].s == z || D[1].s == z) continue;
                add({4, 0, z, v, 0});
              }
        if (t == RC)
          gen2(D, ph, 0, [&](const Cert &z) {
            M m = evalC(D, t, z);
            if ((m & (X[t] - L[t])).any()) cs.push_back({z, m, t, false});
            return cs.size() < 4000;
          });
        for (;;) {
          M g = X[t] - L[t];
          if (!g.any()) break;
          int best = 0;
          Cd *bc = 0;
          for (auto &z : cs) {
            int n = (z.m & g).cnt();
            if (!popu.empty()) {
              D_ Q = leafD(D, t, z.z);
              if (Q.size() == 3)
                n = n * (4 + std::min(6, (int)log2(1 + popu[rk(Q)])));
              else
                n *= 14;
            }
            if (n > best) {
              best = n;
              bc = &z;
            }
          }
          if (!bc) break;
          L[t] = L[t] | bc->m;
          R.c[t].push_back(bc->z);
          sw();
        }
      }
    for (int t = 0; t < 2; t++)
      for (int y = 0; y < 64; y++)
        while ((X[t] - L[t]).r[y]) {
          int x = __builtin_ctzll((X[t] - L[t]).r[y]);
          Chain ch;
          int c = !t;
          if (chain(D, x, y, c, ch, 2)) {
            Cert z{ch.seed ? 2 : 1, {}, ch.sw, ch.sb, {}};
            D_ E = D;
            int cc = c;
            for (int i = (int)ch.st.size() - 1; i >= 0; i--) {
              St s = ch.st[i];
              z.st.push_back({}); // indices refer to the order kept by preds
              z.st.back() = Step{0, s.i, s.x, s.kk, s.V};
            } // fixed below
            // recompute with list order: preds used repl/push_back order
            D_ P = D;
            for (auto &s : z.st) {
              St o{s.q, s.x, s.k, s.V};
              if (o.i < 0) {
                s = o.V < 0 ? Step{3, 0, 0, 0, 0} : Step{4, 0, o.x, o.V, 0};
                if (o.V >= 0) P.push_back({1 - cc, o.V, o.x});
              } else {
                int sq = P[o.i].s, i = 0;
                for (int j = 0; j < (int)E.size(); j++)
                  if (E[j].s == sq) i = j;
                s = {5, fq(E.size(), i), o.x, o.kk, o.V + 1};
                P[o.i] = {cc, o.kk, o.x};
                if (o.V >= 0) P.push_back({1 - cc, o.V, sq});
              }
              E = applyS(E, cc, s);
              cc = 1 - cc;
            }
            if (ch.seed == 2) {
              const Cd &q = sdx.at(rk(E))[ch.sx];
              z.sw = q.z.sw;
              z.sb = q.z.sb;
              D_ S3 = E;
              std::sort(S3.begin(), S3.end(), ltm);
              Step s = q.z.st[0];
              int i0 = s.q == 0 ? 0 : s.q == 1 ? 1 : 2;
              int ix = 0;
              for (int j = 0; j < 3; j++)
                if (E[j].s == S3[i0].s) ix = j;
              s.q = fq(3, ix);
              z.st.push_back(s);
            }
            M m = evalC(D, t, z);
            if (!m.has(x, y)) {
              fprintf(stderr, "chain mismatch\n");
              abort();
            }
            L[t] = L[t] | m;
            R.c[t].push_back(z);
            sw();
          } else if ([&] {
                       D_ X;
                       for (auto &m : D)
                         if (m.s != RS) X.push_back(m);
                       u32 i = bf.id(X, RC ? x : y, t);
                       if (!bf.par[i]) return false;
                       // walk back to a settled claim or to a seed
                       Cert z{1, {}, 0, 0, {}};
                       D_ E = D;
                       int cc = c;
                       for (;;) {
                         u32 p = bf.par[i];
                         D_ Xa;
                         int ga, ta;
                         bf.dec(i, Xa, ga, ta);
                         int ww = RC ? ga : K0, bb = RC ? K0 : ga;
                         if (z.st.size() && E.size() <= 3 && avail(E) && Fm(E, 1 - cc).has(ww, bb)) {
                           z.leaf = 1;
                           break;
                         }
                         if (p == 1) {
                           z.leaf = 2;
                           z.sw = ww;
                           z.sb = bb;
                           break;
                         }
                         if (E.size() == 4) {
                           z.leaf = 2;
                           z.sw = ww;
                           z.sb = bb;
                           std::vector<int> mv;
                           u32 j = i;
                           while (bf.par[j] != 1) {
                             u32 p2 = bf.par[j] - 2;
                             D_ A, B;
                             int g1, g2, t1, t2;
                             bf.dec(j, A, g1, t1);
                             bf.dec(p2, B, g2, t2);
                             if (g1 != g2)
                               mv.push_back(g2 * 64 + g1);
                             else {
                               int fr = -1, to = -1;
                               for (size_t k = 0; k < 3; k++)
                                 if (A[k].s != B[k].s) {
                                   fr = B[k].s;
                                   to = A[k].s;
                                 }
                               mv.push_back(fr * 64 + to);
                             }
                             j = p2;
                           }
                           D_ B;
                           int g2, t2;
                           bf.dec(j, B, g2, t2);
                           B.push_back({RC, 3, RS});
                           auto key = [&](D_ Q, int w, int b, int tt) {
                             std::sort(Q.begin(), Q.end(),
                                       [](const Mn &a, const Mn &b) { return a.s < b.s; });
                             std::string o =
                                 std::to_string(w) + "." + std::to_string(b) + "." + std::to_string(tt);
                             for (auto &m : Q)
                               o += "." + std::to_string(m.kind()) + "." + std::to_string(m.s);
                             return o;
                           };
                           std::string l =
                               key(E, ww, bb, 1 - cc) + " " + key(B, RC ? g2 : K0, RC ? K0 : g2, t2);
                           for (int k = mv.size() - 1; k >= 0; k--) l += " " + std::to_string(mv[k]);
#pragma omp critical
                           exts.insert(l);
                           break;
                         }
                         D_ Xb;
                         int gb, tb;
                         bf.dec(p - 2, Xb, gb, tb); // step from b to a by cc
                         Step s;
                         if (ga != gb) {
                           bool cap = Xb.size() > Xa.size();
                           s = {3, 0, 0, 0, 0};
                           if (cap)
                             for (auto &m : Xb)
                               if (m.s == ga) s = {4, 0, ga, m.k, 0};
                         } else {
                           Mn from{-1, 0, 0}, to{-1, 0, 0};
                           auto in = [](const D_ &L, const Mn &m) {
                             for (auto &o : L)
                               if (o.c == m.c && o.k == m.k && o.s == m.s) return true;
                             return false;
                           };
                           for (auto &m : Xb)
                             if (m.c == cc && !in(Xa, m)) from = m;
                           for (auto &m : Xa)
                             if (!in(Xb, m)) to = m;
                           int V = 0;
                           for (auto &m : Xb)
                             if (m.c != cc && m.s == to.s) V = m.k + 1;
                           int ix = 0;
                           for (int j = 0; j < (int)E.size(); j++)
                             if (E[j].s == to.s) ix = j;
                           s = {5, -1 - ix, from.s, from.k, V};
                           if (ix > 2) {
                             fprintf(stderr, "index\n");
                             abort();
                           }
                           s.q = fq(E.size(), ix);
                         }
                         z.st.push_back(s);
                         E = applyS(E, cc, s);
                         cc = 1 - cc;
                         i = p - 2;
                       }
                       M m = evalC(D, t, z);
                       if (!m.has(x, y)) {
                         fprintf(stderr, "path mismatch %zu\n", z.st.size());
                         return false;
                       }
                       L[t] = L[t] | m;
                       R.c[t].push_back(z);
                       plen += z.st.size();
                       pcnt++;
                       sw();
                       return true;
                     }()) {
          } else {
            bool al = false;
            pres(D, x, y, c, [&](const D_ &E, int w2, int b2, int mode) {
              if (al) return;
              if (upper(E, mode == 4 ? c : 1 - c, 2).has(w2, b2)) al = true;
            });
            if (al) {
              static long op = 0;
              if (op++ < 300)
                fprintf(stderr, "open %d.%d %d.%d t%d w%d b%d\n", D[0].kind(), D[0].s, D[1].kind(), D[1].s, t,
                        x, y);
              X[t].r[y] &= ~(1ull << x);
              continue;
            }
            X[t].r[y] &= ~(1ull << x);
            R.dead[t].push_back(64 * y + x);
          }
        }
    // rounds needed
    M x = ZERO, y = ZERO;
    for (auto &z : R.c[0]) x = x | (evalC(D, 0, z) & A[0]);
    for (auto &z : R.c[1]) y = y | (evalC(D, 1, z) & A[1]);
    R.n = 0;
    while (!sub(X[0], x) || !sub(X[1], y)) {
      growM(A[0], A[1], x, y);
      if (++R.n > 80) abort();
    }
    // drop useless sources greedily from the front (own base)
    total += X[0].cnt() + X[1].cnt();
    R.tot = X[0].cnt() + X[1].cnt();
    nsrc += R.c[0].size() + R.c[1].size();
  }
  printf("final rows %zu total %ld sources %ld\n", fin.size(), total, nsrc);
  fflush(stdout);
  // base rows with four men
  std::vector<RowP> b2;
  std::unordered_set<u32> need;
  for (u32 r : all)
    if (lv2[r]) {
      RowP R;
      R.lv = lv2[r];
      R.D = D2(r);
      b2.push_back(R);
    }
#pragma omp parallel for schedule(dynamic, 16) num_threads(4)
  for (size_t q = 0; q < b2.size(); q++) {
    RowP &R = b2[q];
    D_ D = R.D;
    std::vector<Cd> cs;
    for (int ph = 0; ph < 2; ph++) {
      for (int t = 0; t < 2; t++) {
        int c = !t;
        auto add = [&](Step s) {
          D_ E = applyS(D, c, s);
          if (sealedD(E) || !avail(E)) return;
          if (E.size() == 2 && lv2[r2(E)] >= R.lv) return;
          Cert z{1, E, 0, 0, {s}};
          M m = evalC(D, t, z);
          if (m.any()) cs.push_back({z, m, t, E.size() == 2});
        };
        for (int i = 0; i < 2; i++)
          if (D[i].c == c)
            asrc(D, i, c, ph, [&](int x, int kk, u64) {
              if (!ph && kk == 0 && D[i].k == 0 && abs(x - D[i].s) == 16 && bes(D, i, c)) return;
              for (int v = ph ? 1 : -1; v < (ph ? 3 : 0); v++) add({5, fq(2, i), x, kk, v + 1});
            });
        if (ph)
          for (int z = 0; z < 64; z++)
            for (int v = 1; v < 3; v++) {
              if (D[0].s == z || D[1].s == z) continue;
              add({4, 0, z, v, 0});
            }
      }
      {
        M U[2] = {ZERO, ZERO};
        for (auto &z : cs) U[z.t] = U[z.t] | z.m;
        M AA = allowM(D, RC), f = Fm(D, RC);
        gen2(D, ph, 0, [&](const Cert &z) {
          if (z.E.size() == 2 && lv2[r2(z.E)] >= R.lv) return true;
          M m = evalC(D, RC, z);
          if ((m - U[RC]).any()) {
            cs.push_back({z, m, RC, z.E.size() == 2});
            U[RC] = U[RC] | m;
          }
          (void)AA;
          return (f - U[RC]).any();
        });
      }
      if (!ph) {
        auto it = sd2.find(r2(D));
        if (it != sd2.end())
          for (auto &s : it->second) {
            Cert z{2, D, s.w, s.b, {}};
            cs.push_back({z, evalC(D, s.t, z), s.t, false});
          }
      }
      if (coverBase(D, cs, R)) break;
      if (ph) {
        static int nf = 0;
        if (nf++ < 5)
          fprintf(stderr, "base4 fail lv %d cands %zu %d.%d %d.%d\n", R.lv, cs.size(), D[0].kind(), D[0].s,
                  D[1].kind(), D[1].s);
      }
    }
  }
  auto collect = [&](const RowP &R) {
    for (int t = 0; t < 2; t++)
      for (auto &z : R.c[t])
        if (z.leaf == 1) {
          D_ E = leafD(R.D, t, z);
          if (E.size() == 3) need.insert(rk(E));
        }
  };
  for (auto &R : fin) collect(R);
  size_t n1 = need.size();
  for (auto &R : b2) collect(R);
  {
    FILE *f = fopen((std::string("ext") + av[1] + ".txt").c_str(), "w");
    for (auto &l : exts) fprintf(f, "%s\n", l.c_str());
    fclose(f);
  }
  printf("paths %ld steps %ld\n", (long)pcnt, (long)plen);
  printf("base4 rows %zu; five-man rows needed %zu, with base4 %zu\n", b2.size(), n1, need.size());
  fflush(stdout);
  // five-man rows, highest level first
  std::vector<std::vector<u32>> by(256);
  for (u32 r : need) by[lvl[r]].push_back(r);
  std::vector<RowP> b3;
  for (int L = 255; L > 0; L--) {
    auto &v = by[L];
    std::sort(v.begin(), v.end());
    size_t o = b3.size();
    b3.resize(o + v.size());
// two passes: sequential preference uses the set as it stands at the start of the level
#pragma omp parallel for schedule(dynamic, 16) num_threads(4)
    for (size_t i = 0; i < v.size(); i++) {
      RowP &R = b3[o + i];
      R.lv = L;
      D_ D = D3(v[i]);
      std::vector<Cd> cs;
      for (int t = 0; t < 2; t++) {
        int c = !t;
        for (int j = 0; j < 3; j++)
          if (D[j].c == c)
            asrc(D, j, c, false, [&](int x, int kk, u64) {
              if (kk == 0 && D[j].k == 0 && abs(x - D[j].s) == 16 && bes(D, j, c)) return;
              Step s{5, fq(3, j), x, kk, 0};
              D_ E = applyS(D, c, s);
              if (sealedD(E)) return;
              u32 e = rk(E);
              if (!lvl[e] || lvl[e] >= L) return;
              Cert z{1, E, 0, 0, {s}};
              M m = evalC(D, t, z);
              if (m.any()) cs.push_back({z, m, t, need.count(e) > 0});
            });
      }
      auto it = sd3.find(v[i]);
      if (it != sd3.end())
        for (auto &s : it->second) {
          Cert z{2, D, s.w, s.b, {}};
          cs.push_back({z, evalC(D, s.t, z), s.t, false});
        }
      {
        M U = ZERO, f = Fm(D, RC);
        for (auto &z : cs)
          if (z.t == RC) U = U | z.m;
        gen2(D, 0, L, [&](const Cert &z) {
          M m = evalC(D, RC, z);
          if ((m - U).any()) {
            cs.push_back({z, m, RC, need.count(rk(z.E)) > 0});
            U = U | m;
          }
          return (f - U).any();
        });
      }
      auto i2 = dx.find(v[i]);
      if (i2 != dx.end())
        for (auto &z : i2->second) cs.push_back(z);
      if (!coverBase(D, cs, R)) {
        fprintf(stderr, "base5 fail %u lv %d cands %zu\n", v[i], L, cs.size());
      }
    }
    for (size_t i = 0; i < v.size(); i++) {
      RowP &R = b3[o + i];
      for (int t = 0; t < 2; t++)
        for (auto &z : R.c[t])
          if (z.leaf == 1) {
            u32 e = rk(leafD(R.D, t, z));
            if (need.insert(e).second) by[lvl[e]].push_back(e);
          }
    }
  }
  long s3 = 0, r3 = 0;
  for (auto &R : b3) {
    s3 += R.c[0].size() + R.c[1].size();
    r3 += R.n;
  }
  long s2 = 0, rr2 = 0;
  for (auto &R : b2) {
    s2 += R.c[0].size() + R.c[1].size();
    rr2 += R.n;
  }
  long rf = 0;
  for (auto &R : fin) rf += R.n;
  printf("five-man rows %zu sources %ld rounds %ld; four-man sources %ld rounds %ld; final rounds %ld\n",
         b3.size(), s3, r3, s2, rr2, rf);
  FILE *o = fopen((std::string("plan") + av[1] + ".txt").c_str(), "w");
  std::stable_sort(b3.begin(), b3.end(), [](const RowP &a, const RowP &b) { return a.lv < b.lv; });
  std::stable_sort(b2.begin(), b2.end(), [](const RowP &a, const RowP &b) { return a.lv < b.lv; });
  for (auto &R : b3) emitRow(o, 'V', R);
  for (auto &R : b2) emitRow(o, 'B', R);
  for (auto &R : fin) emitRow(o, 'F', R);
  fclose(o);
}
