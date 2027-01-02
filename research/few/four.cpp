// C9 M3. Search backwards from every static four-man position.
// A successful bounded search gives only a candidate, never a proof of reach.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <map>
#include <stdexcept>
#include <sstream>
#include <string>
#include <vector>

namespace {
using U = uint64_t;
enum Kind { P, N, B, R, Q, K };
struct Man { int sq, color, kind; };
constexpr U bit(int s) { return U(1) << s; }
int file(int s) { return s % 8; }
int rank(int s) { return s / 8; }
int forward(int c) { return c ? -8 : 8; }
int relativeRank(int s, int c) { return rank(s ^ (56*c)); }
bool pawnSquare(int s) { return s >= 8 && s < 56; }
int pop(U &mask) {
    int s = __builtin_ctzll(mask);
    mask &= mask-1;
    return s;
}

U reach[2][6][64], between[64][64];
void geometry() {
    for (int a=0; a<64; ++a) for (int b=0; b<64; ++b) {
        if (a == b) continue;
        int dx = abs(file(a)-file(b)), dy = abs(rank(a)-rank(b));
        int d = std::max(dx,dy);
        bool line = !dx || !dy, diag = dx == dy;
        if (line || diag) {
            int step = (b-a)/d;
            for (int s=a+step; s!=b; s+=step) between[a][b] |= bit(s);
        }
        for (int c=0; c<2; ++c) {
            if (dx == 1 && rank(b)-rank(a) == 1-2*c) reach[c][P][a] |= bit(b);
            if (dx*dy == 2) reach[c][N][a] |= bit(b);
            if (diag) reach[c][B][a] |= bit(b);
            if (line) reach[c][R][a] |= bit(b);
            if (line || diag) reach[c][Q][a] |= bit(b);
            if (d == 1) reach[c][K][a] |= bit(b);
        }
    }
}
constexpr int rookHome[] = {7,0,63,56};
U fixed[16];
struct Board {
    // Kings always occupy slots 0 and 1. Further entries need no sorting.
    Man m[16];
    int n = 0, rights = 0, ep = -1;
    U occ = 0;
    void add(Man a) { assert(!(occ & bit(a.sq))); occ |= bit(a.sq); m[n++] = a; }
    void remove() { occ ^= bit(m[--n].sq); }
    void put(int i, Man a) {
        occ ^= bit(m[i].sq) ^ bit(a.sq);
        m[i] = a;
    }
    bool has(Man a) const {
        for (int i=0; i<n; ++i)
            if (m[i].sq == a.sq && m[i].color == a.color && m[i].kind == a.kind)
                return true;
        return false;
    }
    bool attacked(int s, int c) const {
        for (int i=c; i<n; ++i) {
            auto a = m[i];
            if (a.color == c && (reach[c][a.kind][a.sq] & bit(s)) &&
                !(occ & between[a.sq][s])) return true;
        }
        return false;
    }
    bool safe(int c) const { return !attacked(m[c].sq,1-c); }
    int target(int s, int c) const {
        if (relativeRank(s,c) != 3) return -1;
        if ((file(s) && has({s-1,1-c,P})) || (file(s)<7 && has({s+1,1-c,P})))
            return s-forward(c);
        return -1;
    }
    // c is the last mover. The supplied board already has c's king safe.
    // A previous right lost on this ply can be ignored: retaining fewer
    // rights never removes an actual non-castling move from this search.
    // Reintroduce the required right explicitly when undoing a castle.
    // Only the enumerated root must have an exact absent target. Earlier
    // plies may have had an unused target. An undone ep capture forces one.
    bool back(int c, int depth, bool exactField=false) {
        // A surviving home pawn has blocked the corner throughout the
        // game. Test restored pieces too, even on the final search ply.
        for (int i=2;i<n;++i) if (m[i].kind==B) {
            int side=m[i].color, x=m[i].sq^(56*side);
            if ((x==0 || x==7) && has({(x==0 ? 9 : 14)^(56*side),side,P})) return false;
        }
        if (!depth) return true;
        if (ep != -1) {
            int t = ep, d = t+forward(c), s = t-forward(c);
            if (occ & (bit(s)|bit(t)) || target(d,c) != t) return false;
            for (int i=2; i<n; ++i) if (m[i].sq==d && m[i].kind==P && m[i].color==c) {
                put(i,{s,c,P});
                ep = -1;
                bool ok = safe(1-c) && back(1-c,depth-1);
                ep = t;
                put(i,{d,c,P});
                return ok;
            }
            return false;
        }
        for (int i=c; i<n; ++i) {
            Man a=m[i];
            int d=a.sq;
            if (a.color != c || fixed[rights] & bit(d)) continue;
            auto test = [&](int s, int kind, bool quiet, bool capture) {
                if (occ & bit(s)) return false;
                put(i,{s,c,kind});
                bool ok = quiet && safe(1-c) && back(1-c,depth-1);
                if (capture && !ok) {
                    // Keep the restored blocker while testing the previous
                    // mover's safety. Its kind matters on the next ply.
                    add({d,1-c,N});
                    if (safe(1-c)) {
                        for (int k : {N,B,R,Q,P}) {
                            if (k==P && !pawnSquare(d)) continue;
                            m[n-1].kind=k;
                            if (back(1-c,depth-1)) { ok=true; break; }
                        }
                    }
                    remove();
                }
                if (!ok && kind==P && capture && relativeRank(d,c)==5 &&
                    !(occ & bit(d-forward(c)))) {
                    add({d-forward(c),1-c,P});
                    ep=d;
                    ok=safe(1-c) && back(1-c,depth-1);
                    ep=-1;
                    remove();
                }
                put(i,a);
                return ok;
            };
            if (a.kind != P) {
                U src = reach[c][a.kind][d] & ~occ;
                while (src) {
                    int s=pop(src);
                    if (!(between[d][s] & occ) && test(s,a.kind,true,true)) return true;
                }
            }
            if ((a.kind==P && relativeRank(d,c)>1) ||
                (a.kind!=K && relativeRank(d,c)==7)) {
                int s=d-forward(c);
                if (test(s,P,true,false)) return true;
                if (file(d) && test(s-1,P,false,true)) return true;
                if (file(d)<7 && test(s+1,P,false,true)) return true;
                if (relativeRank(d,c)==3 && !(occ & bit(s)) && (!exactField || target(d,c)==-1) &&
                    test(s-forward(c),P,true,false)) return true;
            }
        }
        int h=56*c, d=m[c].sq;
        if (d==h+2 || d==h+6) {
            int j=2*c+(d==h+2), r=rookHome[j], t=(h+4+d)/2;
            if (occ & (bit(h+4)|bit(r)) || (d==h+2 && (occ & bit(h+1)))) return false;
            for (int i=2; i<n; ++i) if (m[i].sq==t && m[i].kind==R && m[i].color==c) {
                put(i,{r,c,R});
                put(c,{h+4,c,K});
                rights |= 1<<j;
                bool ok=safe(c) && safe(1-c) && !attacked(t,1-c) && back(1-c,depth-1);
                rights ^= 1<<j;
                put(c,{d,c,K});
                put(i,{t,c,R});
                return ok;
            }
        }
        return false;
    }
};

#include "forward.hpp"
#include "rights.hpp"
#include "layouts.hpp"

struct Count {
    U total=0, possible=0, doubleCheck=0, reached=0;
    bool record(Board &b,int c,int depth,bool witness=false) {
        ++total;
        U before=b.occ;
        if (witness) ++reached;
        bool ok=witness || !depth || b.back(c,depth,true);
        if (ok) {
            ++possible;
            int victim=b.m[1-c].sq, checks=0;
            for (int i=2; i<4; ++i) {
                auto a=b.m[i];
                checks+=a.color==c && (reach[c][a.kind][a.sq]&bit(victim)) &&
                        !(between[a.sq][victim]&b.occ);
            }
            doubleCheck+=checks==2;
        }
        assert(before==b.occ && b.n==4);
        return ok;
    }
    Count &operator+=(Count b) {
        reached+=b.reached; total+=b.total; possible+=b.possible; doubleCheck+=b.doubleCheck;
        return *this;
    }
};
using Row=std::array<Count,4>;
Row count(int a,int z,int depth,const Forward *fw,bool gaps) {
    Row result{};
    Board b;
    for (int p=0;p<64;++p) for (int q=(a==z?p+1:0);q<64;++q) {
        if (p==q || (a%5==P && !pawnSquare(p)) || (z%5==P && !pawnSquare(q))) continue;
        const auto *layer=fw ? &fw->layers[Forward::index(a*64+p,z*64+q)] : nullptr;
        for (int w=0;w<64;++w) {
            if (w==p || w==q) continue;
            U black=~(reach[0][K][w]|bit(w)|bit(p)|bit(q));
            while (black) {
                int k=pop(black);
                b.n=0; b.occ=0;
                b.add({w,0,K}); b.add({k,1,K}); b.add({p,a/5,a%5}); b.add({q,z/5,z%5});
                int available=0;
                if (a%5==R || z%5==R)
                    for (int j=0;j<4;++j)
                        if (b.m[j/2].sq==4+56*(j/2) && b.has({rookHome[j],j/2,R}))
                            available|=1<<j;
                for (int c=0;c<2;++c) if (b.safe(c)) {
                    b.ep=-1;
                    for (int r=available;;r=(r-1)&available) {
                        b.rights=r;
                        bool known=!r && layer && (layer->seen[1-c][w]&bit(k));
                        bool ok=result[__builtin_popcount(r)].record(b,c,depth,known);
                        if (gaps && !r && !known && ok && a%5==P && z%5==P) {
                            #pragma omp critical
                            std::cerr<<"gap "<<a/5<<' '<<p<<' '<<z/5<<' '<<q<<' '
                                     <<w<<' '<<k<<' '<<1-c<<'\n';
                        }
                        if (fw && fw->promoteKnight && !r && !known && ok) {
                            #pragma omp critical
                            std::cerr<<"rest "<<a<<' '<<p<<' '<<z<<' '<<q<<' '
                                     <<w<<' '<<k<<' '<<1-c<<'\n';
                        }
                        if (!r) break;
                    }
                    if (a==P && z==5+P) {
                        int s=c?q:p;
                        int t=b.target(s,c);
                        if (t!=-1 && !(b.occ & (bit(t)|bit(t-forward(c))))) {
                            b.ep=t;
                            result[3].record(b,c,depth);
                        }
                    }
                }
            }
        }
    }
    return result;
}
} // namespace

int main(int argc,char **argv) {
    geometry();
    for (int r=0;r<16;++r) for (int j=0;j<4;++j) if (r&(1<<j))
        fixed[r]|=bit(4+56*(j/2))|bit(rookHome[j]);
    if (argc==2 && std::string(argv[1])=="--rights") {
        Rights::check();
        return 0;
    }
    if (argc==3 && std::string(argv[1])=="--layouts") {
        layouts(std::stoi(argv[2]));
        return 0;
    }
    int depth=argc>1 ? std::stoi(argv[1]) : 3;
    if (depth<0 || depth>12) throw std::invalid_argument("depth must be 0..12");
    std::unique_ptr<Forward> fw;
    bool gaps=argc==3 && std::string(argv[2])=="--pawn-gaps";
    bool promote=argc==3 && std::string(argv[2])=="--promote";
    if (promote || gaps || (argc==3 && (std::string(argv[2])=="--forward" || std::string(argv[2])=="--captures"))) {
        fw=std::make_unique<Forward>();
        fw->promoteKnight=promote;
        fw->run(promote || gaps || std::string(argv[2])=="--captures");
    } else if (argc>2) throw std::invalid_argument("expected depth [--forward|--captures|--pawn-gaps|--promote]");
    Row rows[100]{}, totals{};
    std::string kinds="PNBRQpnbrq";
    #pragma omp parallel for schedule(dynamic)
    for (int i=0;i<100;++i) if (i/10<=i%10)
        rows[i]=count(i/10,i%10,depth,fw.get(),gaps);
    std::cout<<"men field static candidates rejected candidate_double_checks";
    if (fw) std::cout<<" reached unresolved";
    std::cout<<'\n';
    Count all;
    auto show=[&](Count s) {
        std::cout<<s.total<<' '<<s.possible<<' '<<s.total-s.possible<<' '<<s.doubleCheck;
        if (fw) std::cout<<' '<<s.reached<<' '<<s.possible-s.reached;
        std::cout<<'\n';
    };
    for (int i=0;i<100;++i) for (int f=0;f<4;++f) if (rows[i][f].total) {
        totals[f]+=rows[i][f];
        all+=rows[i][f];
        std::cout<<kinds[i/10]<<kinds[i%10]<<' '<<"012E"[f]<<' ';
        show(rows[i][f]);
    }
    for (int f=0;f<4;++f) {
        std::cout<<"sum "<<"012E"[f]<<' ';
        show(totals[f]);
    }
    std::cout<<"sum all "; show(all);
    std::cout<<"depth "<<depth<<" cumulative_candidate "<<3895474+all.possible<<'\n';
}
