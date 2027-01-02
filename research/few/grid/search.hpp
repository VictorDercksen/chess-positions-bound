#pragma once
// forward search over single positions with one right: R at home, K0 at home
struct BF {
  std::vector<u32> par;
  std::vector<u32> q;
  static const u32 S6 = 33554432u;
  u32 S5;
  int kp(int a, int b) { return a * 10 + b; }
  u32 id(const D_ &X, int g, int t) { // X without the rook
    D_ x = X;
    std::sort(x.begin(), x.end(), ltm);
    int H = RC;
    if (x.size() == 3) {
      int P = -1, N = -1, n = -1;
      for (auto &m : x) {
        if (m.k == 0 && m.c == H)
          P = m.s;
        else if (m.k == 1 && m.c == H)
          N = m.s;
        else if (m.k == 1 && m.c != H)
          n = m.s;
        else
          return ~0u;
      }
      if (P < 0 || N < 0 || n < 0) return ~0u;
      return ((((u32)P * 64 + N) * 64 + n) * 64 + g) * 2 + t;
    }
    if (x.size() == 2)
      return S6 + (((kp(x[0].kind(), x[1].kind()) * 64 + x[0].s) * 64 + x[1].s) * 64 + g) * 2 + t;
    if (x.size() == 1) return S6 + 100u * 524288u + ((x[0].kind() * 64 + x[0].s) * 64 + g) * 2 + t;
    return ~0u;
  }
  void dec(u32 i, D_ &X, int &g, int &t) {
    X.clear();
    if (i < S6) {
      t = i & 1;
      i >>= 1;
      g = i & 63;
      i >>= 6;
      int n = i & 63;
      i >>= 6;
      int N = i & 63;
      i >>= 6;
      X = {{RC, 0, (int)i}, {RC, 1, N}, {1 - RC, 1, n}};
      return;
    }
    i -= S6;
    if (i < 100u * 524288u) {
      t = i & 1;
      i >>= 1;
      g = i & 63;
      i >>= 6;
      int b = i & 63;
      i >>= 6;
      int a = i & 63;
      i >>= 6;
      int k = i;
      X = {{k / 10 / 5, k / 10 % 5, a}, {k % 10 / 5, k % 10 % 5, b}};
      return;
    }
    i -= 100u * 524288u;
    t = i & 1;
    i >>= 1;
    g = i & 63;
    i >>= 6;
    int a = i & 63;
    i >>= 6;
    X = {{(int)i / 5, (int)i % 5, a}};
  }
  void push(const D_ &X, int g, int t, u32 p) {
    u32 i = id(X, g, t);
    if (i == ~0u || par[i]) return;
    par[i] = p;
    q.push_back(i);
  }
  bool att(const D_ &X, int c, int z, u64 oc) {
    for (auto &m : X)
      if (m.c == c) {
        if (m.k == 0 ? (PA[c][m.s] >> z & 1) : (geo(m.k, m.s, z) && !(BT[m.s][z] & oc))) return true;
      }
    return false;
  }
  void run() {
    u64 R = 1ull << RS, K = 1ull << K0;
    for (size_t h = 0; h < q.size(); h++) {
      u32 i = q[h];
      D_ X;
      int g, t;
      dec(i, X, g, t);
      D_ Y = X;
      Y.push_back({RC, 3, RS});
      auto ok = [&](const D_ &Z, int g2) {
        u64 oc = R | K | 1ull << g2;
        for (auto &m : Z) oc |= 1ull << m.s;
        if (t == RC) return !att(Z, 1 - RC, K0, oc);
        D_ W = Z;
        W.push_back({RC, 3, RS});
        return !att(W, RC, g2, oc) && !(KA[K0] >> g2 & 1) && g2 != K0;
      };
      u64 oc = R | K | 1ull << g;
      for (auto &m : X) oc |= 1ull << m.s;
      if (t != RC)
        for (int z = 0; z < 64; z++)
          if (KA[g] >> z & 1 && !((R | K) >> z & 1)) {
            D_ Z;
            bool own = false;
            for (auto &m : X) {
              if (m.s == z) {
                if (m.c == t) own = true;
              } else
                Z.push_back(m);
            }
            if (own) continue;
            if (ok(Z, z)) push(Z, z, 1 - t, i + 2);
          }
      for (size_t a = 0; a < X.size(); a++)
        if (X[a].c == t) {
          auto mv = [&](int z, int k) {
            if ((R | K | 1ull << g) >> z & 1) return;
            D_ Z;
            for (size_t b = 0; b < X.size(); b++) {
              if (b == a)
                Z.push_back({t, k, z});
              else if (X[b].s == z) {
                if (X[b].c == t) return;
              } else
                Z.push_back(X[b]);
            }
            if (ok(Z, g)) push(Z, g, 1 - t, i + 2);
          };
          int s = X[a].s, k = X[a].k;
          if (k) {
            for (int z = 0; z < 64; z++)
              if (geo(k, s, z) && (k == 1 || !(BT[s][z] & oc))) mv(z, k);
          } else {
            int f = t ? -8 : 8;
            auto pm = [&](int z) {
              if (z < 8 || z > 55)
                for (int p = 1; p < 5; p++) mv(z, p);
              else
                mv(z, 0);
            };
            if (!(oc >> (s + f) & 1)) {
              pm(s + f);
              if ((s >> 3) == (t ? 6 : 1) && !(oc >> (s + 2 * f) & 1)) {
                bool e = false;
                for (auto &m : X)
                  if (m.c != t && m.k == 0 && (m.s >> 3) == ((s + 2 * f) >> 3) && abs(m.s - s - 2 * f) == 1)
                    e = true;
                if (!e) pm(s + 2 * f);
              }
            }
            for (int z = 0; z < 64; z++)
              if (PA[t][s] >> z & 1 && (oc >> z & 1) && !(1ull << g >> z & 1)) pm(z);
          }
        }
    }
  }
};
