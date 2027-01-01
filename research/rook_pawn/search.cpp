// Exploratory retrograde search for S11. Square numbers follow ChessBound/Rules.
// The lone extra man is an a-pawn or any of its four promotions.
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;

enum Kind { P, N, B, R, Q };
constexpr int sizeOfTable = 5 * 64 * 64 * 64 * 2;
constexpr int draw = -1; // capture of the last non-king
using Squares = vector<int>;
array<Squares, 64> king, knight;
array<array<Squares, 8>, 64> rays;

void geometry() {
    for (int s = 0; s < 64; ++s) {
        int i = 0;
        for (int dx = -2; dx <= 2; ++dx)
            for (int dy = -2; dy <= 2; ++dy) {
                if (!dx && !dy) continue;
                bool jump = abs(dx * dy) == 2;
                if (!jump && (abs(dx) > 1 || abs(dy) > 1)) continue;
                int x = s % 8 + dx, y = s / 8 + dy;
                while (0 <= x && x < 8 && 0 <= y && y < 8) {
                    int t = 8*y + x;
                    if (jump) { knight[s].push_back(t); break; }
                    if (rays[s][i].empty()) king[s].push_back(t);
                    rays[s][i].push_back(t);
                    x += dx;
                    y += dy;
                }
                if (!jump) ++i;
            }
    }
}

bool adjacent(int a, int b) {
    return abs(a%8 - b%8) <= 1 && abs(a/8 - b/8) <= 1;
}

struct State {
    Kind k;
    int s, w, b;
    bool black;
    int id() const { return (((k*64 + s)*64 + w)*64 + b)*2 + black; }

    // Attacks by the extra man with the white king as the only blocker.
    template<class F> void attacks(F visit) const {
        if (k == P) { visit(s+9); return; }
        if (k == N) {
            for (int t : knight[s]) if (t != w) visit(t);
            return;
        }
        for (const auto &ray : rays[s]) {
            if (ray.empty()) continue;
            int d = abs(s - ray.front());
            bool straight = d == 1 || d == 8;
            if ((k == B && straight) || (k == R && !straight)) continue;
            for (int t : ray) {
                if (t == w) break;
                visit(t);
            }
        }
    }

    template<class F> void successors(F visit) const {
        if (black) {
            bool unsafe[64] = {};
            attacks([&](int t){ unsafe[t] = true; });
            for (int t : king[b])
                if (!adjacent(t, w) && !unsafe[t])
                    visit(t == s ? draw : State{k,s,w,t,false}.id());
            return;
        }
        for (int t : king[w])
            if (t != s && !adjacent(t,b)) visit(State{k,s,t,b,true}.id());
        if (k != P) {
            // Black is not in check on White's turn, so cannot block any ray.
            attacks([&](int t){ visit(State{k,t,w,b,true}.id()); });
        } else if (s+8 != w && s+8 != b) {
            if (s == 48) {
                for (Kind q : {N,B,R,Q}) visit(State{q,56,w,b,true}.id());
            } else {
                visit(State{P,s+8,w,b,true}.id());
                if (s == 8 && w != 24 && b != 24) visit(State{P,24,w,b,true}.id());
            }
        }
    }
};

int main() {
    geometry();
    vector<vector<int>> parents(sizeOfTable);
    vector<int> remaining(sizeOfTable), distance(sizeOfTable, -1);
    vector<bool> valid(sizeOfTable);
    queue<int> todo;
    vector<int> roots;
    int states = 0, mates = 0, stale = 0;
    for (Kind k : {P,N,B,R,Q}) for (int s = 0; s < 64; ++s) {
        if (k == P && (s%8 || s < 8 || s > 48)) continue;
        for (int w = 0; w < 64; ++w) for (int b = 0; b < 64; ++b) {
            if (w == s || b == s || adjacent(w,b)) continue;
            bool check = false;
            State{k,s,w,b,true}.attacks([&](int t){ if (t == b) check = true; });
            for (bool black : {false,true}) {
                if (!black && check) continue;
                State p{k,s,w,b,black};
                int i = p.id();
                ++states;
                valid[i] = true;
                if (k == P && b == 56) roots.push_back(i);
                p.successors([&](int t){
                    ++remaining[i]; // king captures stay as permanent draw options
                    if (t != draw) parents[t].push_back(i);
                });
                if (remaining[i]) continue;
                if (black && check) {
                    ++mates;
                    distance[i] = 0;
                    todo.push(i);
                } else ++stale;
            }
        }
    }
    for (int i = 0; i < sizeOfTable; ++i) assert(valid[i] || parents[i].empty());
    // Least fixed point of forced mate. Black must have no escape.
    while (!todo.empty()) {
        int t = todo.front();
        todo.pop();
        for (int i : parents[t]) {
            if (distance[i] >= 0) continue;
            if (i%2 && --remaining[i] != 0) continue;
            distance[i] = distance[t]+1;
            todo.push(i);
        }
    }
    int wins = 0;
    for (int i : roots) if (distance[i] >= 0) {
        ++wins;
        cout << "counterexample candidate s=" << i/8192 << " w=" << i/128%64
             << " black=" << i%2 << " distance=" << distance[i] << '\n';
    }
    cout << states << " states, " << mates << " mates, " << stale << " stalemates\n"
         << roots.size() << " corner states, " << wins << " White wins\n";
    // Kd6, a6 against Ka8. Replay a departure, a check and the wrong reply.
    State line[] = {{P,40,43,56,true}, {P,40,43,57,false}, {P,48,43,57,true},
                    {P,48,43,58,false}, {Q,56,43,58,true}};
    for (int j = 0; j < 5; ++j) {
        int i = line[j].id();
        assert(valid[i]);
        if (j) {
            bool legal = false;
            line[j-1].successors([&](int t){ if (t == i) legal = true; });
            assert(legal);
        }
        cout << "line ply " << j << " mate distance " << distance[i] << '\n';
    }
    return wins != 0;
}
