#pragma once
/* Sets of king pairs as 64 words of 64 bits: word b, bit w, for the white king on w and
the black king on b. Men other than kings form a short list. Mirrors ChessBound/Few/Four/Grid. */
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <array>
#include <algorithm>
typedef uint64_t u64;
struct M {
  u64 r[64];
  M operator&(const M &o) const {
    M x;
    for (int i = 0; i < 64; i++) x.r[i] = r[i] & o.r[i];
    return x;
  }
  M operator|(const M &o) const {
    M x;
    for (int i = 0; i < 64; i++) x.r[i] = r[i] | o.r[i];
    return x;
  }
  M operator-(const M &o) const {
    M x;
    for (int i = 0; i < 64; i++) x.r[i] = r[i] & ~o.r[i];
    return x;
  }
  bool operator==(const M &o) const { return !memcmp(r, o.r, 512); }
  bool any() const {
    u64 z = 0;
    for (int i = 0; i < 64; i++) z |= r[i];
    return z;
  }
  int cnt() const {
    int z = 0;
    for (int i = 0; i < 64; i++) z += __builtin_popcountll(r[i]);
    return z;
  }
  bool has(int w, int b) const { return r[b] >> w & 1; }
};
struct Mn {
  int c, k, s;
  int kind() const { return c * 5 + k; }
};
typedef std::vector<Mn> D_;
static int RC = -1, RS = -1, K0 = -1;
static u64 BT[64][64];
static bool LN[64][64], DG[64][64];
static u64 KN[64], KA[64], PA[2][64];
static M FAR, ALL, ZERO, EX[64], FREE1[64];
static void rwinit() {
  memset(&ZERO, 0, 512);
  memset(&ALL, 255, 512);
  for (int a = 0; a < 64; a++) {
    KN[a] = KA[a] = PA[0][a] = PA[1][a] = 0;
    for (int b = 0; b < 64; b++) {
      BT[a][b] = 0;
      LN[a][b] = DG[a][b] = 0;
      if (a == b) continue;
      int dx = (b & 7) - (a & 7), dy = (b >> 3) - (a >> 3);
      int ax = abs(dx), ay = abs(dy);
      if (std::max(ax, ay) == 1) KA[a] |= 1ull << b;
      if (ax * ay == 2) KN[a] |= 1ull << b;
      if (ax == 1 && dy == 1) PA[0][a] |= 1ull << b;
      if (ax == 1 && dy == -1) PA[1][a] |= 1ull << b;
      if (!dx || !dy || ax == ay) {
        (ax == ay ? DG : LN)[a][b] = 1;
        int sx = (dx > 0) - (dx < 0), sy = (dy > 0) - (dy < 0);
        for (int q = a + sx + 8 * sy; q != b; q += sx + 8 * sy) BT[a][b] |= 1ull << q;
      }
    }
  }
  for (int b = 0; b < 64; b++) FAR.r[b] = ~(KA[b] | 1ull << b);
  if (RC == 0)
    for (int b = 0; b < 64; b++) FAR.r[b] &= 1ull << K0;
  if (RC == 1)
    for (int b = 0; b < 64; b++)
      if (b != K0) FAR.r[b] = 0;
  for (int s = 0; s < 64; s++)
    for (int b = 0; b < 64; b++) EX[s].r[b] = b == s ? ~0ull : 1ull << s;
}
static bool geo(int k, int a, int b) {
  return k == 1   ? KN[a] >> b & 1
         : k == 2 ? DG[a][b]
         : k == 3 ? LN[a][b]
         : k == 4 ? (DG[a][b] || LN[a][b])
                  : false;
}
// states in which the man attacks the king of the other colour; stat = static blockers
static M chk(const Mn &m, u64 stat) {
  M x;
  u64 att = 0;
  u64 row[64];
  for (int z = 0; z < 64; z++) {
    row[z] = 0;
    if (z == m.s) continue;
    if (m.k == 0) {
      if (PA[m.c][m.s] >> z & 1) row[z] = ~0ull;
    } else if (geo(m.k, m.s, z) && !(BT[m.s][z] & stat))
      row[z] = m.k == 1 ? ~0ull : ~BT[m.s][z];
  }
  if (m.c == 0) {
    for (int b = 0; b < 64; b++) x.r[b] = row[b];
  } else {
    memset(&x, 0, 512);
    for (int w = 0; w < 64; w++)
      if (row[w])
        for (int b = 0; b < 64; b++)
          if (row[w] >> b & 1) x.r[b] |= 1ull << w;
  }
  return x;
}
static u64 KS(u64 m) {
  u64 a = 0x0101010101010101ull, h = a << 7;
  u64 x = m | ((m & ~h) << 1) | ((m & ~a) >> 1);
  return (x | x << 8 | x >> 8);
} // includes self
static M spread(int c, const M &m) {
  if (c == RC) return M{};
  M x; // king c steps (excluding self only when bit absent)
  if (c == 0) {
    u64 a = 0x0101010101010101ull, h = a << 7;
    for (int b = 0; b < 64; b++) {
      u64 v = m.r[b], s = ((v & ~h) << 1) | ((v & ~a) >> 1);
      u64 y = v | s;
      x.r[b] = s | y << 8 | y >> 8;
    }
  } else {
    for (int b = 0; b < 64; b++) {
      u64 z = 0, k = KA[b];
      while (k) {
        int q = __builtin_ctzll(k);
        k &= k - 1;
        z |= m.r[q];
      }
      x.r[b] = z;
    }
  }
  return x;
}
static u64 occ(const D_ &D, int skip = -1) {
  u64 o = 0;
  for (int i = 0; i < (int)D.size(); i++)
    if (i != skip) o |= 1ull << D[i].s;
  return o;
}
static M freeM(const D_ &D) {
  M x = FAR;
  for (auto &m : D) x = x - EX[m.s];
  return x;
}
static M exU(u64 p) {
  M x = ZERO;
  while (p) {
    int q = __builtin_ctzll(p);
    p &= p - 1;
    x = x | EX[q];
  }
  return x;
}
static bool sealedD(const D_ &D) {
  static const int cr[4][2] = {{0, 9}, {7, 14}, {56, 49}, {63, 54}};
  for (auto &q : cr)
    for (auto &m : D)
      if (m.k == 2 && m.s == q[0])
        for (auto &p : D)
          if (p.k == 0 && p.s == q[1] && p.c == (q[1] > 31) && m.c == p.c) return true;
  return false;
}
static M chkset(const D_ &D, int c, u64 extra, int skip = -1) {
  M x = ZERO;
  for (int i = 0; i < (int)D.size(); i++)
    if (i != skip && D[i].c == c) x = x | chk(D[i], (occ(D, skip) | extra) & ~(1ull << D[i].s));
  return x;
}
// king un-move
static void uk(int c, const std::vector<M> &A, size_t i, M front, M F, M &out) {
  if (i == A.size()) {
    out = out | (front & spread(c, F));
    return;
  }
  uk(c, A, i + 1, front - A[i], F, out);
  uk(c, A, i + 1, front, F - A[i], out);
}
static D_ repl(const D_ &D, int i, Mn m) {
  D_ E = D;
  E[i] = m;
  return E;
}
// upper: last mover colour c
static M upper(const D_ &D, int c, int opt = 0) {
  M out = ZERO;
  if (sealedD(D)) return out;
  M fr = freeM(D);
  M P = fr - chkset(D, c, 0);
  (void)P;
  if (opt != 3) {
    std::vector<M> A;
    for (int i = 0; i < (int)D.size(); i++)
      if (D[i].c == c) A.push_back(chk(D[i], occ(D, i)));
    uk(c, A, 0, fr, fr, out);
  }
  int f = c ? -8 : 8;
  for (int i = 0; i < (int)D.size(); i++)
    if (D[i].c == c && D[i].s != RS) {
      int y = D[i].s, k = D[i].k;
      u64 ot = occ(D, i);
      auto add = [&](int x, int kk, u64 path, u64 keep) {
        if ((path | 1ull << x) & ot) return;
        if (kk == 0 && (x < 8 || x > 55)) return;
        D_ E = D;
        E[i] = {c, kk, x};
        if (sealedD(E)) return;
        M a = fr - exU(path | 1ull << x);
        a = a - chk({c, kk, x}, ot | keep);
        a = a - chkset(D, c, keep | 1ull << x, i);
        out = out | a;
      };
      if (opt == 3) {
        if (k == 0 && (y >> 3) == (c ? 4 : 3)) add(y - 2 * f, 0, 1ull << (y - f), 0);
        continue;
      }
      if (k) {
        for (int x = 0; x < 64; x++)
          if (geo(k, x, y)) add(x, k, k == 1 ? 0 : BT[x][y], 1ull << y);
      }
      bool last = (y >> 3) == (c ? 0 : 7);
      if (k == 0 || last) {
        int x = y - f;
        if (x >= 0 && x < 64) add(x, 0, 0, opt == 1 ? 1ull << y : 0);
        for (int dx = -1; dx <= 1; dx += 2) {
          int q = (y & 7) + dx;
          if (q < 0 || q > 7) continue;
          int x = y - f + dx;
          if (x < 0 || x > 63) continue;
          add(x, 0, 0, 1ull << y);
          if (k == 0 && (y >> 3) == (c ? 2 : 5)) {
            if (!(ot >> (y - f) & 1) && !(ot >> (y + f) & 1))
              add(x, 0, (1ull << (y - f)) | (1ull << (y + f)), 1ull << (y - f));
          }
        }
        if (k == 0 && (y >> 3) == (c ? 4 : 3)) {
          bool e = false;
          for (auto &m : D)
            if (m.c != c && m.k == 0 && (m.s >> 3) == (y >> 3) && abs(m.s - y) == 1) e = true;
          if (!e || opt == 2) add(y - 2 * f, 0, 1ull << (y - f), opt == 1 ? 1ull << y : 0);
        }
      }
      if (k == 3) {
        int base = c ? 56 : 0;
        for (int sh = 0; sh < 2; sh++) {
          int rk = base + (sh ? 5 : 3), kg = base + (sh ? 6 : 2), h = base + (sh ? 7 : 0);
          if (y != rk) continue;
          u64 need = (1ull << (base + 4)) | (1ull << h) | (sh ? 0 : 1ull << (base + 1));
          if (need & ot || (ot >> kg & 1)) continue;
          // states with king c on kg
          M z = ZERO;
          for (int o = 0; o < 64; o++) {
            int w = c ? o : kg, b = c ? kg : o;
            if (!fr.has(w, b) || need >> o & 1) continue;
            u64 oc = ot | need & ~(sh ? 0 : 1ull << (base + 1));
            if (opt == 1) oc |= 1ull << y | 1ull << kg;
            bool bad = false;
            auto at = [&](const Mn &m) {
              if (m.k == 0) return bool(PA[m.c][m.s] >> o & 1);
              return geo(m.k, m.s, o) && !(BT[m.s][o] & oc & ~(1ull << m.s));
            };
            if (at({c, 3, h})) bad = true;
            for (int j = 0; j < (int)D.size(); j++)
              if (j != i && D[j].c == c && at(D[j])) bad = true;
            if (KA[base + 4] >> o & 1) bad = true;
            if (!bad) z.r[b] |= 1ull << w;
          }
          out = out | z;
        }
      }
    }
  return out;
}
// F: both kings safe and the side that moved last could have come from such a square
static M Smask(const D_ &D) {
  if (sealedD(D)) return ZERO;
  for (auto &m : D)
    if (m.k == 2 && 0) return ZERO;
  return freeM(D) - chkset(D, 0, 0) - chkset(D, 1, 0);
}
static M Fm(const D_ &D, int t) {
  M S = Smask(D);
  return S & spread(1 - t, S);
}
static M colw(int c, int s) {
  M x;
  for (int b = 0; b < 64; b++) x.r[b] = c == 0 ? 1ull << s : (b == s ? ~0ull : 0);
  return x;
}
struct Src {
  int i, x, kk, V;
}; // man i came from x with kind kk, captured V(-1 none); i=-1 king
template <class G> static void asrc(const D_ &D, int i, int c, bool cap, G g) { // enumerate origins
  if (D[i].s == RS) return;
  int y = D[i].s, k = D[i].k, f = c ? -8 : 8;
  u64 ot = occ(D, i);
  if (k)
    for (int x = 0; x < 64; x++)
      if (geo(k, x, y)) {
        u64 p = k == 1 ? 0 : BT[x][y];
        if (((p | 1ull << x) & ot) == 0) g(x, k, p);
      }
  if (k == 0 || (y >> 3) == (c ? 0 : 7)) {
    if (!cap) {
      int x = y - f;
      if (x >= 8 && x < 56 && !(ot >> x & 1)) {
        g(x, 0, 0ull);
        if (k == 0 && (y >> 3) == (c ? 4 : 3) && !(ot >> (y - 2 * f) & 1)) g(y - 2 * f, 0, 1ull << x);
      }
    } else
      for (int dx = -1; dx <= 1; dx += 2) {
        int q = (y & 7) + dx;
        if (q < 0 || q > 7) continue;
        int x = y - f + dx;
        if (x >= 8 && x < 56 && !(ot >> x & 1)) g(x, 0, 0ull);
      }
  }
}
static bool pawnok(const Mn &m) { return m.k || (m.s >= 8 && m.s < 56); }
