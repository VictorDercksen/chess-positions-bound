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
    void run() {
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
