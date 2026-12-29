// C9 exploration. Normalise to a white extra man by reflecting ranks and
// exchanging colours. Start both colours from actual replayed games.
// Compare a necessary last-move test with forward paths, position by position.
// No en passant target is possible with fewer than two pawns.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

// w is the owner's king, b the defender's king, p the extra man.
// t = 0 means the owner plays next. Normalised pawns advance by eight.

int x(int s) { return s % 8; }
int y(int s) { return s / 8; }
int distance(int a, int b) { return max(abs(x(a) - x(b)), abs(y(a) - y(b))); }
string square(int s) { return string{char('a' + x(s)), char('1' + y(s))}; }
struct State {
    int w, b, p, t;
    int id() const { return (((w * 64 + b) * 64 + p) * 2 + t); }
};
array<vector<int>, 64> king;
bool attacks(char kind, int p, int b, int w, int block = -1) {
    if (p == b)
        return false;
    int dx = x(b) - x(p), dy = y(b) - y(p);
    if (kind == 'P')
        return abs(dx) == 1 && dy == 1;
    if (kind == 'N')
        return abs(dx * dy) == 2;
    bool line = dx == 0 || dy == 0;
    bool diag = abs(dx) == abs(dy);
    if (!(line && kind != 'B') && !(diag && kind != 'R'))
        return false;
    int step = (b - p) / distance(b, p);
    for (int s = p + step; s != b; s += step)
        if (s == w || s == block)
            return false;
    return true;
}
bool valid(char kind, State s) {
    return distance(s.w, s.b) > 1 && s.p != s.b && s.p != s.w &&
           (kind != 'P' || (y(s.p) > 0 && y(s.p) < 7)) &&
           (s.t || !attacks(kind, s.p, s.b, s.w));
}

// Undo a last move. Allow an enemy man on the destination before a
// capture. In particular this man could have blocked a line check.
bool predecessor(char k, State s, bool rights) {
    auto [w, b, p, t] = s;
    if (!t) {
        // Only the defending king could have moved. At its old square an
        // adjacent diagonal bishop check cannot be discovered. The bishop
        // must have just arrived, even if the king then took another man.
        for (int a : king[b]) {
            if (a == p || distance(a, w) <= 1)
                continue;
            if (k != 'B' || y(p) == 7 || distance(p, a) != 1 || !attacks('B', p, a, w))
                return true;
            for (int u : king[p])
                if (u != w && u != a && x(p) != x(u) && y(p) != y(u))
                    return true;
        }
        return false;
    }
    // With a right, neither owner piece could have moved last.
    if (rights)
        return false;
    for (int a : king[w])
        if (a != p && distance(a, b) > 1 && !attacks(k, p, b, a, w))
            return true;
    if (k == 'R' && ((w == 6 && p == 5) || (w == 2 && p == 3)))
        return true;
    // A diagonal pawn capture covers en passant too. A pawn can
    // also account for a newly promoted man on the last rank.
    if ((k == 'P' && y(p) > 1) || y(p) == 7) {
        for (int a : king[p])
            if (y(a) + 1 == y(p) && a != w && a != b && !attacks('P', a, b, w))
                return true;
        if (k == 'P' && y(p) == 3 && p - 8 != w && p - 8 != b && p - 16 != w && p - 16 != b &&
            !attacks('P', p - 16, b, w))
            return true;
    }
    if (k != 'P')
        for (int a = 0; a < 64; ++a)
            if (a != w && a != b && a != p && attacks(k, a, p, w, b) && !attacks(k, a, b, w, p))
                return true;
    return false;
}

struct Four {
    int w, b, p, n, t;
};
array<vector<int>, 64> knight;
const string types = "PNBRQ";
array<array<vector<int>, 64>, 2> rays;
bool between(int p, int n, int a) {
    int d = distance(p, a), delta = (a - p) / d;
    return (n - p) % delta == 0 && (n - p) / delta > 0 && (n - p) / delta < d;
}
struct Graph {
    vector<Four> promotions;
    // k indexes types. Explore K+P against K+N, then K+B and K+R
    // against K+N, retaining only the captures needed for a lower bound.
    // Keep one black knight through promotion. It can block a line
    // until the very move on which White takes it.
    void explore(int k, const vector<Four> &starts) {
        vector<uint8_t> vis(1 << 25);
        vector<uint32_t> q;
        auto push = [&](int w, int b, int p, int n, int t) {
            if (w == p || w == n || b == p || b == n || n == p || distance(w, b) <= 1)
                return;
            if (t ? attacks('N', n, w, b) : attacks(types[k], p, b, w, n))
                return;
            int id = State{w, b, p, t}.id() * 64 + n;
            if (!vis[id]) {
                vis[id] = 1;
                q.push_back(id);
            }
        };
        for (auto s : starts)
            push(s.w, s.b, s.p, s.n, s.t);
        for (size_t i = 0; i < q.size(); ++i) {
            unsigned v = q[i];
            int n = v % 64, t = (v >> 6) % 2, p = (v >> 7) % 64, b = (v >> 13) % 64,
                w = (v >> 19);
            if (t) {
                for (int a : king[b])
                    push(w, a, p, n, 0);
                for (int a : knight[n])
                    push(w, b, p, a, 0);
            } else {
                for (int a : king[w]) {
                    if (a == n)
                        add(k, {a, b, p, 1});
                    else
                        push(a, b, p, n, 1);
                }
                if (k == 0) {
                    if (y(p) < 6)
                        push(w, b, p + 8, n, 1);
                    else if (p + 8 != w && p + 8 != b && p + 8 != n && !attacks('N', n, w, b))
                        promotions.push_back({w, b, p + 8, n, 1});
                    if (attacks('P', p, n, w)) {
                        if (y(n) == 7)
                            for (int j = 1; j < 5; ++j)
                                add(j, {w, b, n, 1});
                        else
                            add(0, {w, b, n, 1});
                    }
                } else
                    for (int a : rays[k - 2][p]) {
                        if (a == b || a == w || !attacks(types[k], p, a, w, b))
                            continue;
                        if (a == n)
                            add(k, {w, b, n, 1});
                        else if (!between(p, n, a))
                            push(w, b, a, n, 1);
                    }
            }
        }
    }

    vector<uint8_t> seen = vector<uint8_t>(5 << 19);
    vector<pair<int, State>> todo;
    bool right[2][64] = {};
    void add(int k, State s) {
        if (!valid(types[k], s))
            return;
        int id = (k << 19) + s.id();
        if (!seen[id]) {
            seen[id] = 1;
            todo.emplace_back(k, s);
        }
    }
    // Keep the home rook and king fixed. Capture the friendly knight
    // with the other king to enter the three-man layer with a right.
    void rooks(Four seed) {
        int p = seed.p;
        bool vis[64][64][2] = {};
        vector<Four> q;
        auto push = [&](int b, int n, int t) {
            if (distance(4, b) <= 1 || n == 4 || n == p || b == p || b == n)
                return;
            if (!t && (attacks('N', n, b, 4) || attacks('R', p, b, 4, n)))
                return;
            if (!vis[b][n][t]) {
                vis[b][n][t] = true;
                q.push_back({4, b, p, n, t});
            }
        };
        push(seed.b, seed.n, seed.t);
        for (size_t i = 0; i < q.size(); ++i) {
            auto [w, b, r, n, t] = q[i];
            if (t) {
                for (int a : king[b]) {
                    if (a == n && valid('R', {w, a, r, 0}))
                        right[r == 7][a] = true;
                    else
                        push(a, n, 0);
                }
            } else
                for (int a : knight[n])
                    push(b, a, 1);
        }
    }
    // Close the three-man set under quiet moves, including promotions.
    void close() {
        for (size_t i = 0; i < todo.size(); ++i) {
            auto [k, s] = todo[i];
            auto [w, b, p, t] = s;
            if (t) {
                for (int z : king[b])
                    add(k, {w, z, p, 0});
            } else {
                for (int z : king[w])
                    add(k, {z, b, p, 1});
                if (k == 0) {
                    if (p + 8 != w && p + 8 != b) {
                        if (y(p) == 6)
                            for (int j = 1; j < 5; ++j)
                                add(j, {w, b, p + 8, 1});
                        else
                            add(0, {w, b, p + 8, 1});
                        if (y(p) == 1)
                            add(0, {w, b, p + 16, 1});
                    }
                } else {
                    for (int z = 0; z < 64; ++z)
                        if (z != p && z != w && z != b && attacks(types[k], p, z, w, b))
                            add(k, {w, b, z, 1});
                }
            }
        }
    }
    int compare(int c, bool rejected) {
        int total = 0;
        for (int k = 0; k < 6; ++k) {
            char kind = k == 5 ? 'R' : types[k];
            int count = 0, gap = 0, dead = 0;
            for (int w = 0; w < 64; ++w)
                for (int b = 0; b < 64; ++b)
                    for (int p = 0; p < 64; ++p)
                        for (int t = 0; t < 2; ++t) {
                            if (k == 5 && (w != 4 || (p != 0 && p != 7)))
                                continue;
                            State s{w, b, p, t};
                            if (!valid(kind, s))
                                continue;
                            bool lo =
                                k == 5 ? (!t && right[p == 7][b]) : seen[(k << 19) + s.id()];
                            bool hi = predecessor(kind, s, k == 5);
                            if (!hi)
                                ++dead;
                            count += lo;
                            if (lo != rejected) {
                                int flip = c * 56;
                                char name = c ? kind - 'A' + 'a' : kind;
                                char cr =
                                    k == 5 ? (c ? (p ? 'k' : 'q') : (p ? 'K' : 'Q')) : '-';
                                cout << square((c ? b : w) ^ flip) << ' '
                                     << square((c ? w : b) ^ flip) << ' ' << "wb"[t ^ c] << ' '
                                     << name << square(p ^ flip) << ' ' << cr << '\n';
                            }
                            if (lo != hi && ++gap <= 8)
                                cerr << lo << hi << ' ' << kind << ' ' << square(w) << ' '
                                     << square(b) << ' ' << square(p) << ' ' << t << '\n';
                        }
            if (gap)
                throw runtime_error("Forward and backward sets differ");
            total += count;
            cerr << "wb"[c] << ' ' << (k == 5 ? "R+right" : string(1, kind)) << " reached "
                 << count << " gap " << gap << " dead " << dead << '\n';
        }
        return total;
    }
};
int main(int argc, char **argv) {
    if (argc != 3)
        return 1;
    int total = stoi(argv[1]);
    bool rejected = string(argv[2]) == "rejected";
    ios::sync_with_stdio(false);
    for (int a = 0; a < 64; ++a)
        for (int b = 0; b < 64; ++b) {
            for (int k = 2; k <= 3; ++k)
                if (a != b && attacks(types[k], a, b, -1))
                    rays[k - 2][a].push_back(b);
            if (distance(a, b) == 1)
                king[a].push_back(b);
            if (attacks('N', a, b, 0))
                knight[a].push_back(b);
        }
    for (int c = 0; c < 2; ++c) {
        Graph g;
        vector<Four> seeds;
        for (int i = 0; i < 10; ++i) {
            int a, p, w, b, n, t;
            if (!(cin >> a >> p >> w >> b >> n >> t) || a != c ||
                (p ^ (56 * c)) != (i < 8 ? 8 + i : (i == 8 ? 0 : 7)) ||
                (i >= 8 && (w ^ (56 * c)) != 4))
                throw runtime_error("Invalid seed order");
            int f = c * 56;
            Four s{w ^ f, b ^ f, p ^ f, n ^ f, t ^ c};
            if (i < 8)
                seeds.push_back(s);
            else
                g.rooks(s);
        }
        g.explore(0, seeds);
        g.explore(2, g.promotions);
        g.explore(3, g.promotions);
        g.close();
        total += g.compare(c, rejected);
    }
    cout.flush();
    if (!cout)
        return 1;
    cerr << "K=3 candidate N=" << total << '\n';
}
