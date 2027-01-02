/* Which rows with three men besides the kings follow from known games by quiet moves.
Reads games.txt. Writes lvl.bin (round in which each row was settled) and dv.txt (rows reached
from one seed by king steps and one or two moves of a man). */
#include "masks.hpp"
#include <unordered_map>
// closure of five-man rows: row done when F(D,t) is covered for both t by done rows, seeds and king steps
typedef uint32_t u32;
static int CB[10][10][10];
static std::vector<std::array<int, 3>> cmb;
static u32 rk(D_ E) {
  std::sort(E.begin(), E.end(), [](const Mn &a, const Mn &b) {
    int x = a.kind() * 64 + a.s, y = b.kind() * 64 + b.s;
    return x < y;
  });
  return CB[E[0].kind()][E[1].kind()][E[2].kind()] * 262144u + E[0].s * 4096 + E[1].s * 64 + E[2].s;
}
static D_ un(u32 r) {
  auto &c = cmb[r >> 18];
  int p[3] = {int(r >> 12 & 63), int(r >> 6 & 63), int(r & 63)};
  D_ D;
  for (int i = 0; i < 3; i++) D.push_back({c[i] / 5, c[i] % 5, p[i]});
  return D;
}
// Triples that occur after undoing the capture of a knight or bishop
static const char START[] =
    "BBb BBn BBp BBr BQb BQn BQp BRb BRn BRp BRr Bbb Bbq Bbr Bnb Bnn Bnq Bnr Bpb Bpn Bpp Bpq Bpr Bqq "
    "Brq Brr NBb NBn NBp NBq NBr NNb NNp NNq NNr NQb NQn NQp NQq NQr NRb NRn NRp NRq NRr Nbb Nbq Nbr "
    "Nnb Nnq Nnr Npb Npn Npp Npq Npr Nqq Nrq Nrr PBb PBn PBp PBr PNb PNn PNp PNq PNr PPb PPn PQb PQn "
    "PRb PRn Pbb Pbq Pbr Pnb Pnn Pnq Pnr Ppb Ppn QQb QQn Qnb Qnn Qnq Qnr Qpn RQb RQn RRb RRn Rbb Rbr "
    "Rnb Rnn Rnq Rnr Rpb Rpn";
struct Sd {
  int w, b, t;
};
static std::vector<uint8_t> lvl;
static std::unordered_map<u32, std::vector<Sd>> sd;
static bool beside_(const D_ &E, int i, int c) {
  for (auto &m : E)
    if (m.c != c && m.k == 0 && (m.s >> 3) == (E[i].s >> 3) && abs(m.s - E[i].s) == 1) return true;
  return false;
}
// sources for side c man i; quiet
template <class G> static void qsrc(const D_ &D, int c, G g) {
  for (int i = 0; i < 3; i++)
    if (D[i].c == c)
      asrc(D, i, c, false, [&](int x, int kk, u64 path) {
        if (kk == 0 && D[i].k == 0 && abs(x - D[i].s) == 16 && beside_(D, i, c)) return;
        g(i, x, kk, path);
      });
}
struct Dv {
  M m;
  int t;
  u32 r;
  std::vector<int> path;
};
static std::unordered_map<u32, std::vector<Dv>> dv;
static int rowtry(u32 r, bool useall) {
  D_ D = un(r);
  M F[2], L[2], A[2];
  for (int t = 0; t < 2; t++) {
    F[t] = Fm(D, t);
    L[t] = ZERO;
    A[t] = freeM(D) - chkset(D, t, 0);
  }
  if (!F[0].any() && !F[1].any()) return 1;
  auto it = sd.find(r);
  if (it != sd.end())
    for (auto &s : it->second) L[s.t].r[s.b] |= 1ull << s.w;
  auto i2 = dv.find(r);
  if (i2 != dv.end())
    for (auto &q : i2->second) L[q.t] = L[q.t] | (q.m & A[q.t]);
  for (int t = 0; t < 2; t++)
    qsrc(D, !t, [&](int i, int x, int kk, u64 path) {
      D_ E = repl(D, i, {!t, kk, x});
      if (sealedD(E)) return;
      u32 e = rk(E);
      if (lvl[e] && lvl[e] < 255) L[t] = L[t] | ((Fm(E, !t) - exU(path)) & A[t]);
    });
  if (!L[0].any() && !L[1].any()) return 0;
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
int main() {
  rwinit();
  for (int a = 0; a < 10; a++)
    for (int b = a; b < 10; b++)
      for (int c = b; c < 10; c++) {
        CB[a][b][c] = cmb.size();
        cmb.push_back({a, b, c});
      }
  lvl.assign(cmb.size() * 262144ull, 0);
  {
    FILE *f = fopen("games.txt", "r");
    char ln[300], nm[30];
    while (fgets(ln, 300, f)) {
      int ix, ply, w, b, t, n, q[6];
      int k = sscanf(ln, "%s %d %d %d %d %d %d %d %d %d %d %d %d", nm, &ix, &ply, &w, &b, &t, &n, q, q + 1,
                     q + 2, q + 3, q + 4, q + 5);
      if (n != 3 || k < 13) continue;
      D_ D;
      for (int i = 0; i < 3; i++) D.push_back({q[2 * i] / 5, q[2 * i] % 5, q[2 * i + 1]});
      sd[rk(D)].push_back({w, b, t});
    }
    fclose(f);
  }

  std::vector<char> want(cmb.size(), 0);
  for (size_t i = 0; i + 2 < sizeof START; i += 4) {
    int k[3];
    for (int j = 0; j < 3; j++) k[j] = strchr("PNBRQpnbrq", START[i + j]) - "PNBRQpnbrq";
    want[CB[k[0]][k[1]][k[2]]] = 1;
  } // allow ancestors: demote pieces to pawns
  auto col = [&](int k) { return k / 5; };
  bool ch = true;
  while (ch) {
    ch = false;
    for (size_t i = 0; i < cmb.size(); i++)
      if (want[i]) {
        auto c = cmb[i];
        for (int j = 0; j < 3; j++)
          if (c[j] % 5) {
            auto d = c;
            d[j] = col(c[j]) * 5;
            std::sort(d.begin(), d.end());
            int q = CB[d[0]][d[1]][d[2]];
            if (!want[q]) {
              want[q] = 1;
              ch = true;
            }
          }
      }
  }
  int nw = 0;
  for (char c : want) nw += c;
  printf("materials wanted %d, rows with seeds %zu\n", nw, sd.size());
  std::vector<u32> cand;
  for (auto &x : sd)
    if (want[x.first >> 18]) cand.push_back(x.first);
  long tot = 0;
  {
    std::vector<u32> ex;
    struct It {
      u32 r;
      int c;
      M m;
      std::vector<int> path;
      int hops;
    };
    std::vector<It> q;
    for (u32 r : cand)
      if (!rowtry(r, true)) {
        D_ D = un(r);
        auto &S = sd[r];
        for (size_t j = 0; j < S.size() && j < 2; j++) {
          M m = ZERO;
          m.r[S[j].b] = 1ull << S[j].w;
          q.push_back({r, S[j].t, m, {(int)j}, 0});
        }
      }
    for (size_t h = 0; h < q.size(); h++) {
      It a = q[h];
      if (a.hops >= 2) continue;
      D_ D = un(a.r);
      u64 o = occ(D);
      M m = a.m;
      int c = a.c;
      for (int k = 0; k < 4; k++) {
        for (int i = 0; i < 3; i++)
          if (D[i].c == c)
            for (int y = 0; y < 64; y++) {
              if (o >> y & 1) continue;
              D_ E = repl(D, i, {c, D[i].k, y});
              bool ok = false;
              if (D[i].k == 0) {
                if (y == D[i].s + (c ? -8 : 8) && y > 7 && y < 56) ok = true;
              } else if (geo(D[i].k, D[i].s, y) && (D[i].k == 1 || !(BT[D[i].s][y] & o)))
                ok = true;
              if (!ok || sealedD(E)) continue;
              M z = (m - exU(D[i].k < 2 ? 0 : BT[D[i].s][y])) & (freeM(E) - chkset(E, 1 - c, 0));
              if (!z.any()) continue;
              u32 e = rk(E);
              if (!want[e >> 18]) continue;
              auto &V = dv[e];
              int cn = 0;
              for (auto &v : V) cn += v.t == 1 - c;
              if (cn >= 4) continue;
              auto p = a.path;
              for (int u = 0; u < k; u++) p.push_back(-1);
              p.push_back(D[i].kind() * 4096 + D[i].s * 64 + y);
              V.push_back({z, 1 - c, a.r, p});
              ex.push_back(e);
              q.push_back({e, 1 - c, z, p, a.hops + 1});
            }
        m = spread(c, m) & (freeM(D) - chkset(D, 1 - c, 0));
        c = 1 - c;
      }
    }
    std::sort(ex.begin(), ex.end());
    ex.erase(std::unique(ex.begin(), ex.end()), ex.end());
    printf("derived rows %zu\n", ex.size());
    for (u32 e : ex)
      if (!sd.count(e)) cand.push_back(e);
    FILE *o = fopen("dv.txt", "w");
    for (auto &x : dv)
      for (auto &v : x.second) {
        fprintf(o, "%u %d %u %zu", x.first, v.t, v.r, v.path.size());
        for (int u : v.path) fprintf(o, " %d", u);
        fprintf(o, "\n");
      }
    fclose(o);
  }
  for (int rd = 1; rd < 250 && !cand.empty(); rd++) {
    std::vector<u32> nd;
#pragma omp parallel num_threads(4)
    {
      std::vector<u32> my;
#pragma omp for schedule(dynamic, 256)
      for (size_t i = 0; i < cand.size(); i++)
        if (rowtry(cand[i], true)) my.push_back(cand[i]);
#pragma omp critical
      nd.insert(nd.end(), my.begin(), my.end());
    }
    for (u32 r : nd) lvl[r] = rd;
    tot += nd.size();
    std::vector<u32> nx;
    for (u32 r : nd) {
      D_ D = un(r); // forward neighbours: quiet man moves
      u64 o = occ(D);
      auto add = [&](int i, int k, int y) {
        D_ E = repl(D, i, {D[i].c, k, y});
        if (sealedD(E)) return;
        u32 e = rk(E);
        if (want[e >> 18] && !lvl[e]) {
          lvl[e] = 255;
          nx.push_back(e);
        }
      };
      for (int i = 0; i < 3; i++) {
        int s = D[i].s, c = D[i].c, k = D[i].k, f = c ? -8 : 8;
        if (k) {
          for (int y = 0; y < 64; y++)
            if (geo(k, s, y) && !(o >> y & 1) && (k == 1 || !(BT[s][y] & o))) add(i, k, y);
        } else {
          int y = s + f;
          if (!(o >> y & 1)) {
            if (y < 8 || y > 55)
              for (int q = 1; q < 5; q++) add(i, q, y);
            else {
              add(i, 0, y);
              if ((s >> 3) == (c ? 6 : 1) && !(o >> (y + f) & 1)) add(i, 0, y + f);
            }
          }
        }
      }
    }
    for (u32 e : nx) lvl[e] = 0;
    printf("round %d candidates %zu done %zu total %ld\n", rd, cand.size(), nd.size(), tot);
    fflush(stdout);
    if (nd.empty()) break;
    cand.swap(nx);
  }
  FILE *o = fopen("lvl.bin", "wb");
  fwrite(lvl.data(), 1, lvl.size(), o);
  fclose(o);
}
