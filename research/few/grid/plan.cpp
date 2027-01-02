/* A certificate for every row with two men besides the kings, no right and no target.
Reads games.txt, lvl.bin, dv.txt and, if present, pop.bin from an earlier run. Writes plan.txt. */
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
int main(int ac, char **av) {
  rwinit();
  for (int a = 0; a < 10; a++)
    for (int b = a; b < 10; b++)
      for (int c = b; c < 10; c++) {
        CB[a][b][c] = cmb.size();
        cmb.push_back({a, b, c});
      }
  lvl.resize(cmb.size() * 262144ull);
  {
    FILE *f = fopen("lvl.bin", "rb");
    if (fread(lvl.data(), 1, lvl.size(), f) != lvl.size()) abort();
    fclose(f);
  }
  lv2.assign(409600, 0);
  std::unordered_map<u32, std::vector<Sd>> order3;
  {
    FILE *f = fopen("games.txt", "r");
    char ln[300], nm[30];
    while (fgets(ln, 300, f)) {
      int ix, ply, w, b, t, n, q[6];
      int k = sscanf(ln, "%s %d %d %d %d %d %d %d %d %d %d %d %d", nm, &ix, &ply, &w, &b, &t, &n, q, q + 1,
                     q + 2, q + 3, q + 4, q + 5);
      D_ D;
      for (int i = 0; i < n && 7 + 2 * i + 1 < k; i++)
        D.push_back({q[2 * i] / 5, q[2 * i] % 5, q[2 * i + 1]});
      if (n == 2)
        sd2[r2(D)].push_back({w, b, t});
      else if (n == 3)
        sd3[rk(D)].push_back({w, b, t});
    }
    fclose(f);
  }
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
          all.push_back(r2(D));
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
  // final rows
  {
    FILE *f = fopen("pop.bin", "rb");
    if (f) {
      popu.resize(lvl.size());
      if (fread(popu.data(), 2, popu.size(), f) != popu.size()) abort();
      fclose(f);
    }
  }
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
          if (chain(D, x, y, c, ch, 2) || chain(D, x, y, c, ch, 5)) {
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
            M m = evalC(D, t, z);
            if (!m.has(x, y)) {
              fprintf(stderr, "chain mismatch\n");
              abort();
            }
            L[t] = L[t] | m;
            R.c[t].push_back(z);
            sw();
          } else {
            bool al = false;
            pres(D, x, y, c, [&](const D_ &E, int w2, int b2, int mode) {
              if (al) return;
              if (upper(E, mode == 4 ? c : 1 - c, 2).has(w2, b2)) al = true;
            });
            if (al) {
              fprintf(stderr, "open\n");
              abort();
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
    if (lv2[r] && !sealedD(D2(r))) { // a shut-in bishop is never reached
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
    std::vector<uint16_t> np(lvl.size(), 0);
    for (auto &R : fin)
      for (int t = 0; t < 2; t++)
        for (auto &z : R.c[t])
          if (z.leaf == 1) {
            D_ E = leafD(R.D, t, z);
            if (E.size() == 3) {
              auto &x = np[rk(E)];
              if (x < 60000) x++;
            }
          }
    FILE *f = fopen("pop.bin", "wb");
    fwrite(np.data(), 2, np.size(), f);
    fclose(f);
  }
  printf("base4 rows %zu; five-man rows needed %zu, with base4 %zu\n", b2.size(), n1, need.size());
  fflush(stdout);
  // five-man rows, highest level first
  std::unordered_map<u32, std::vector<std::pair<int, std::vector<int>>>> dv;
  {
    FILE *f = fopen("dv.txt", "r");
    unsigned e, r;
    int t, n;
    while (fscanf(f, "%u %d %u %d", &e, &t, &r, &n) == 4) {
      std::vector<int> p(n + 1);
      p[0] = r;
      for (int i = 1; i <= n; i++)
        if (fscanf(f, "%d", &p[i]) != 1) abort();
      dv[e].push_back({t, p});
    }
    fclose(f);
  }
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
      auto i2 = dv.find(v[i]);
      if (i2 != dv.end())
        for (auto &d : i2->second) {
          int j = d.second[1];
          Cert z{2, {}, 0, 0, {}};
          D_ E = D;
          int cc = 1 - d.first;
          for (int k = d.second.size() - 1; k > 1; k--) {
            int u = d.second[k];
            Step s;
            if (u < 0)
              s = {3, 0, 0, 0, 0};
            else {
              int ix = -1;
              for (int a = 0; a < 3; a++)
                if (E[a].s == (u & 63)) ix = a;
              if (ix < 0) abort();
              s = {5, fq(3, ix), u >> 6 & 63, (u >> 12) % 5, 0};
            }
            z.st.push_back(s);
            E = applyS(E, cc, s);
            cc = 1 - cc;
          }
          {
            auto q3 = sd3.find(rk(E));
            if (q3 == sd3.end() || j >= (int)q3->second.size() || q3->second[j].t != 1 - cc) {
              fprintf(stderr, "root\n");
              continue;
            }
            z.sw = q3->second[j].w;
            z.sb = q3->second[j].b;
          }
          M m = evalC(D, d.first, z);
          if (m.any()) cs.push_back({z, m, d.first, false});
        }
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
  FILE *o = fopen(ac > 1 ? av[1] : "plan.txt", "w");
  std::stable_sort(b3.begin(), b3.end(), [](const RowP &a, const RowP &b) { return a.lv < b.lv; });
  std::stable_sort(b2.begin(), b2.end(), [](const RowP &a, const RowP &b) { return a.lv < b.lv; });
  for (auto &R : b3) emitRow(o, 'V', R);
  for (auto &R : b2) emitRow(o, 'B', R);
  for (auto &R : fin) emitRow(o, 'F', R);
  fclose(o);
}
