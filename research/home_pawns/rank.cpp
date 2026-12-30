// C10. Test the T4 + last-move criterion of research/exact/REPORT.md.
// No input from m0.cpp. Two unordered knight pairs and four ternary rook
// states. The colour to move is implicit. Distances give decreasing ranks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint64_t;
constexpr Mask bit(int s) { return Mask{1} << s; }
constexpr int corner[] = {0, 7, 56, 63}, power[] = {1, 3, 9, 27};
constexpr int pairs = 40 * 39 / 2;
constexpr int missing = 255;

int dark(int s) { return 1 ^ ((s ^ (s >> 3)) & 1); }
bool jump(int a, int b) {
    int x = a % 8 - b % 8, y = a / 8 - b / 8;
    return x*x + y*y == 5;
}

struct Pair {
    Mask mask;
    int parity;
    bool checks[2];
    std::vector<int> steps;
};
struct Rooks {
    Mask mask = 0;
    int parity = 0, rights = 0;
    std::vector<int> next[2], prev[2];
};
std::vector<Pair> knights;
std::array<Rooks, 81> rooks;

void geometry() {
    // The 32 central squares and the eight wing squares.
    std::vector<int> free;
    for (int s = 16; s < 48; ++s) free.push_back(s);
    for (int x : corner) {
        free.push_back(x);
        free.push_back(x ^ 1);
    }
    for (int a : free) for (int b : free) if (a < b)
        knights.push_back({bit(a)|bit(b), dark(a)^dark(b),
            {jump(a,4)||jump(b,4), jump(a,60)||jump(b,60)}, {}});
    if (knights.size() != pairs) throw std::logic_error("pair count");
    for (auto& a : knights) for (int j = 0; j < pairs; ++j) {
        Mask diff = a.mask ^ knights[j].mask;
        if (__builtin_popcountll(diff) == 2 &&
            jump(__builtin_ctzll(diff), 63 - __builtin_clzll(diff)))
            a.steps.push_back(j);
    }
    for (int r = 0; r < 81; ++r) for (int i = 0; i < 4; ++i) {
        // 0 = retained, 1 = back home with no right, 2 = shifted.
        int digit = r / power[i] % 3;
        int square = corner[i] ^ (digit == 2);
        rooks[r].mask |= bit(square);
        rooks[r].parity ^= dark(square);
        if (!digit) rooks[r].rights |= 1 << i;
        int next = r + ((digit == 2 ? 1 : 2) - digit) * power[i];
        rooks[r].next[i/2].push_back(next);
        rooks[next].prev[i/2].push_back(r);
    }
}

struct State {
    int r, w, b;
    int index() const { return (r*pairs + w)*pairs + b; }
    static State decode(int i) { return {i/pairs/pairs, i/pairs%pairs, i%pairs}; }
    int turn() const { return rooks[r].parity ^ knights[w].parity ^ knights[b].parity; }
    bool checked(int side) const { return knights[side ? w : b].checks[side]; }
    // Generate reversible pair changes and directed rook changes.
    // The caller handles checks, including those made on the last ply.
    template<class Visit>
    void visit(bool reverse, Visit emit) const {
        int mover = turn() ^ reverse;
        Mask blocked = rooks[r].mask | knights[mover ? w : b].mask;
        for (int pair : knights[mover ? b : w].steps)
            if (!(knights[pair].mask & blocked))
                emit(mover ? State{r,w,pair} : State{r,pair,b});
        auto& choices = reverse ? rooks[r].prev[mover] : rooks[r].next[mover];
        for (int t : choices)
            if (!(rooks[t].mask & (knights[w].mask | knights[b].mask)))
                emit(State{t,w,b});
    }
};

int pairAt(int a, int b) {
    for (int j = 0; j < pairs; ++j)
        if (knights[j].mask == (bit(a) | bit(b))) return j;
    throw std::logic_error("bad starting pair");
}

struct Bucket {
    int valid = 0, parity = 0, dead = 0, reached = 0, largest = 0;
};
int main() {
    geometry();
    State root{0, pairAt(1,6), pairAt(57,62)};
    std::vector<std::uint8_t> rank(81*pairs*pairs, missing);
    rank[root.index()] = 0;
    std::vector<int> layer{root.index()};
    std::cout << "layers";
    for (int d = 0; !layer.empty(); ++d) {
        std::cout << ' ' << layer.size();
        std::vector<int> next;
        for (int i : layer) {
            State s = State::decode(i);
            // A knight check cannot be blocked and there are no captures
            // or king moves. A checked player has no in-class response.
            if (s.checked(s.turn())) continue;
            s.visit(false, [&](State t) {
                if (t.turn() == s.turn()) throw std::logic_error("parity");
                if (rank[t.index()] != missing) return;
                if (d+1 >= missing) throw std::overflow_error("distance");
                rank[t.index()] = d+1;
                next.push_back(t.index());
            });
        }
        layer.swap(next);
    }
    std::array<Bucket, 16> by{};
    std::vector<int> blocked;
    int both = 0;
    for (int i = 0; i < int(rank.size()); ++i) {
        State s = State::decode(i);
        Mask w = knights[s.w].mask, b = knights[s.b].mask;
        bool overlap = (w & b) || ((w | b) & rooks[s.r].mask);
        if (overlap || s.checked(1-s.turn())) {
            if (rank[i] != missing) throw std::logic_error("invalid visit");
        }
        if (overlap) continue;
        Bucket& row = by[rooks[s.r].rights];
        row.valid += !s.checked(0) + !s.checked(1);
        if (s.checked(1-s.turn())) continue;
        ++row.parity;
        bool last = false, smaller = false;
        s.visit(true, [&](State t) {
            if (t.checked(s.turn())) return; // nonmoving king in predecessor
            last = true;
            if (rank[t.index()] + 1 == rank[i]) smaller = true;
        });
        // Classify missing predecessors independently of the distance.
        // Only the two enemy knights can give check in this class.
        bool two = s.turn() ? w == (bit(43)|bit(45)) : b == (bit(19)|bit(21));
        if (two && last) throw std::logic_error("double check with predecessor");
        if (!last) {
            ++row.dead;
            if (two) ++both;
            else {
                if (s.checked(s.turn())) throw std::logic_error("stuck single check");
                blocked.push_back(i);
            }
        }
        bool reached = rank[i] != missing;
        if (reached != (last || i == root.index()) ||
            (reached && i != root.index() && !smaller)) {
            std::cerr << "first mismatch: r w b " << s.r << ' ' << s.w << ' '
                      << s.b << " last " << last << " rank " << int(rank[i]) << '\n';
            return 1;
        }
        if (reached) {
            ++row.reached;
            row.largest = std::max(row.largest, int(rank[i]));
        }
    }
    std::cout << "\ndouble_check " << both << "\nblocked";
    for (int i : blocked) std::cout << ' ' << i;
    std::cout << "\nrights valid parity no_last reached max_rank\n";
    for (int mask = 0; mask < 16; ++mask) {
        auto a = by[mask];
        std::cout << mask << ' ' << a.valid << ' ' << a.parity << ' '
                  << a.dead << ' ' << a.reached << ' ' << a.largest << '\n';
    }
}
