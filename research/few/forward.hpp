// Forward diagnostic for the no-right, no-target rows in four.cpp.
// Keep the two extra men fixed inside a layer. Each row fixes the white
// king and stores all possible black kings. Turn 0 is White to move.
struct Layer {
    using Mask = std::array<U,64>;
    Mask legal[2]{}, seen[2]{};
    bool queued = false;

    static U neighbours(U x) {
        U y = (x << 8) | (x >> 8);
        return y | (((x|y) & 0x7f7f7f7f7f7f7f7fULL) << 1)
                 | (((x|y) & 0xfefefefefefefefeULL) >> 1);
    }

    // Add king moves until stable. Unchanged moves are harmless because
    // these are unions. The move itself must change the moving king.
    void close() {
        bool changed;
        do {
            changed=false;
            for (int w=0;w<64;++w) {
                U added = neighbours(seen[1][w]) & legal[0][w] & ~seen[0][w];
                seen[0][w] |= added;
                changed |= added!=0;
            }
            for (int w=0;w<64;++w) {
                U src=reach[0][K][w], incoming=0;
                while (src) incoming |= seen[0][pop(src)];
                U added = incoming & legal[1][w] & ~seen[1][w];
                seen[1][w] |= added;
                changed |= added!=0;
            }
        } while (changed);
    }
};

struct Forward {
    static constexpr int atoms=10*64;
    std::vector<Layer> layers = std::vector<Layer>(atoms*(atoms-1)/2);
    std::vector<std::pair<int,int>> todo;

    static int index(int a,int b) {
        assert(a!=b);
        if (a>b) std::swap(a,b);
        return b*(b-1)/2+a;
    }
    void queue(int a,int b) {
        Layer &l=layers[index(a,b)];
        if (!l.queued) {
            todo.emplace_back(a,b);
            l.queued=true;
        }
    }
    void init() {
        // No back-rank pawns, overlaps, adjacent kings or attacks on
        // the side which just moved. A checking piece may be pinned.
        #pragma omp parallel for schedule(dynamic)
        for (int a=0;a<atoms;++a) {
            int p=a%64;
            if ((a/64)%5==P && !pawnSquare(p)) continue;
            for (int b=0;b<a;++b) {
                int q=b%64;
                if (p==q || ((b/64)%5==P && !pawnSquare(q))) continue;
                Layer &l=layers[index(a,b)];
                for (int w=0;w<64;++w) {
                    if (p==w || q==w) continue;
                    U black=~(bit(p)|bit(q)|bit(w)|reach[0][K][w]);
                    while (black) {
                        int k=pop(black);
                        Board board;
                        board.add({w,0,K}); board.add({k,1,K});
                        board.add({p,a/320,(a/64)%5}); board.add({q,b/320,(b/64)%5});
                        for (int t=0;t<2;++t)
                            if (board.safe(1-t)) l.legal[t][w] |= bit(k);
                    }
                }
            }
        }
    }
    void transfer(int a,int b) {
        int p=a%64, q=b%64, c=a/320, kind=a/64%5;
        const auto &from=layers[index(a,b)].seen[c];
        auto push = [&](int dest,int promoted,U path) {
            if (dest==q || (path&bit(q))) return;
            int z=(5*c+promoted)*64+dest;
            Layer &to=layers[index(z,b)];
            bool changed=false;
            for (int w=0;w<64;++w) if (!(path&bit(w))) {
                U added=from[w] & ~path & to.legal[1-c][w] & ~to.seen[1-c][w];
                to.seen[1-c][w] |= added;
                changed |= added!=0;
            }
            if (changed) queue(z,b);
        };
        if (kind==P) {
            int s=p+forward(c);
            if (pawnSquare(s)) push(s,P,0);
            else for (int k=N;k<=Q;++k) push(s,k,0);
            // A double step setting a target belongs to a different row.
            if (relativeRank(p,c)==1 &&
                !(b/64==5*(1-c) && rank(q)==rank(s+forward(c)) && abs(file(q)-file(p))==1))
                push(s+forward(c),P,bit(s));
        } else {
            U moves=reach[c][kind][p];
            while (moves) {
                int s=pop(moves);
                push(s,kind,between[p][s]);
            }
        }
    }
    #include "promote.hpp"

    // Keep an extra knight until a pawn takes it. The file pair stays
    // fixed until that capture, so release all five-man masks after each
    // opening. There are 6*6 pawn rank pairs and 64 knight squares.
    void spare(int p,int q,int w,int b,int t,int c,int n) {
        std::vector<Layer> local(36*64);
        std::vector<int> work;
        int ca=rank(p)==6, cb=rank(q)==6;
        auto square=[](int home,int steps) { return home+steps*forward(rank(home)==6); };
        for (int i=0;i<36;++i) {
            int a=square(p,i/6), z=square(q,i%6);
            if (a==z) continue;
            for (int j=0;j<64;++j) {
                if (j==a || j==z) continue;
                auto &l=local[i*64+j];
                U blocked=bit(a)|bit(z)|bit(j);
                U attacks[2]{};
                attacks[ca]|=reach[ca][P][a];
                attacks[cb]|=reach[cb][P][z];
                attacks[c]|=reach[c][N][j];
                for (int x=0;x<64;++x) if (!(blocked&bit(x))) {
                    U legal=~(blocked|bit(x)|reach[0][K][x]);
                    l.legal[0][x]=legal & ~attacks[0];
                    if (!(attacks[1]&bit(x))) l.legal[1][x]=legal;
                }
            }
        }
        if (!(local[n].legal[t][w]&bit(b))) throw std::runtime_error("Bad knight start");
        local[n].seen[t][w]|=bit(b);
        local[n].queued=true;
        work.push_back(n);
        for (size_t i=0;i<work.size();++i) {
            int key=work[i], pair=key/64, j=key%64;
            int a=square(p,pair/6), z=square(q,pair%6);
            Layer &l=local[key];
            l.queued=false;
            l.close();
            auto send=[&](Layer &to,int mover) {
                bool changed=false;
                for (int x=0;x<64;++x) {
                    U added=l.seen[mover][x] & to.legal[1-mover][x] & ~to.seen[1-mover][x];
                    changed |= added!=0;
                    to.seen[1-mover][x]|=added;
                }
                return changed && !to.queued;
            };
            auto quiet=[&](int dest,int mover) {
                if (send(local[dest],mover)) {
                    local[dest].queued=true;
                    work.push_back(dest);
                }
            };
            U knight=reach[c][N][j] & ~(bit(a)|bit(z));
            while (knight) quiet(64*pair+pop(knight),c);
            if (pair/6<5) quiet(key+6*64,ca);
            if (pair%6<5) quiet(key+64,cb);
            auto capture=[&](int s,int mover,int other) {
                if (c==mover || !(reach[mover][P][s]&bit(j))) return;
                auto promote=[&](int kind) {
                    int man=(5*mover+kind)*64+j;
                    if (send(layers[index(man,other)],mover)) queue(man,other);
                };
                if (pawnSquare(j)) promote(P);
                else for (int kind=N;kind<=Q;++kind) promote(kind);
            };
            launch(a,ca,320*cb+z,c,j,l.seen[ca]);
            launch(z,cb,320*ca+a,c,j,l.seen[cb]);
            capture(a,ca,320*cb+z);
            capture(z,cb,320*ca+a);
        }
    }
    void run(bool captures) {
        init();
        for (int i=0;i<120;++i) {
            int p,q,w,k,t;
            if (!(std::cin>>p>>q>>w>>k>>t) || p<0 || p>=q || q>=64 ||
                w<0 || w>=64 || k<0 || k>=64 || t<0 || t>1 ||
                (rank(p)!=1 && rank(p)!=6) || (rank(q)!=1 && rank(q)!=6))
                throw std::runtime_error("Invalid home pair");
            int a=p+320*(rank(p)==6), b=q+320*(rank(q)==6);
            Layer &l=layers[index(a,b)];
            if (l.queued || !(l.legal[t][w]&bit(k))) throw std::runtime_error("Bad seed");
            l.seen[t][w] |= bit(k);
            queue(a,b);
        }
        if (captures) {
            for (int i=0;i<184;++i) {
                int p,q,w,k,t,c,n;
                if (!(std::cin>>p>>q>>w>>k>>t>>c>>n) || p<0 || p>=q || q>=64 ||
                    w<0 || w>=64 || k<0 || k>=64 || t<0 || t>1 ||
                    c<0 || c>1 || n<0 || n>63 ||
                    (rank(p)!=1 && rank(p)!=6) || (rank(q)!=1 && rank(q)!=6))
                    throw std::runtime_error("Invalid knight input");
                spare(p,q,w,k,t,c,n);
            }
        }
        if (promoteKnight) promoted();
        for (size_t i=0;i<todo.size();++i) {
            auto [a,b]=todo[i];
            Layer &l=layers[index(a,b)];
            l.queued=false;
            l.close();
            transfer(a,b);
            transfer(b,a);
        }
        std::cerr<<"Processed "<<todo.size()<<" layer visits\n";
    }
};
