// Included in Forward. Keep the spare knight through one or two promotions.
// A stage fixes the two coloured kinds and the knight colour. Release its
// masks after sending the captures and saving a few starts for later stages.
struct Start {
    int p, q, n;
    Layer::Mask kings;
};
using Starts = std::map<int,Start>;
std::array<Starts,200> starts;
bool promoteKnight=false;

void launch(int s,int mover,int other,int c,int n,const Layer::Mask &from) {
    if (!promoteKnight || relativeRank(s,mover)!=6) return;
    int p=s+forward(mover), q=other%64;
    if (p==q || p==n) return;
    int b=other/64;
    // Retain a representative for each bishop complex and for each
    // stationary pawn square. Discarding starts can only lose paths.
    auto shade=[](int x) { return (rank(x)+file(x))%2; };
    for (int k=N;k<=Q;++k) {
        int a=5*mover+k;
        if (b%5!=P && a>b) continue;
        int group=(k==B ? shade(p):0)*64 + (b%5==P ? q : b%5==B ? shade(q) : 0);
        auto &set=starts[(10*a+b)*2+c];
        if (set.count(group)) continue;
        for (int w=0;w<64;++w) if (p!=w && (from[w]&~bit(p))) {
            set.emplace(group,Start{p,q,n,from});
            break;
        }
    }
}

void stage(int a,int b,int c,const Starts &seeds) {
    int ca=a/5, cb=b/5, ka=a%5, kb=b%5;
    int atom[2]={64*a,64*b};
    auto index3=[](int p,int q,int n) { return 4096*p+64*q+n; };
    std::vector<Layer> pool(64*64*64);
    std::vector<int> work;
    // behind[s][x] consists of the destinations cut off by a blocker x.
    U behind[64][64]{};
    for (int s=0;s<64;++s) for (int d=0;d<64;++d) {
        U mid=between[s][d];
        while (mid) behind[s][pop(mid)] |= bit(d);
    }
    for (int p=0;p<64;++p) for (int q=0;q<64;++q) {
        if (p==q || (kb==P && !pawnSquare(q))) continue;
        for (int n=0;n<64;++n) {
            if (p==n || q==n) continue;
            auto &l=pool[index3(p,q,n)];
            U block=bit(p)|bit(q)|bit(n);
            U x=reach[ca][ka][p] & ~(behind[p][q]|behind[p][n]);
            U y=reach[cb][kb][q] & ~(behind[q][p]|behind[q][n]);
            U z=reach[c][N][n];
            for (int w=0;w<64;++w) if (!(block&bit(w))) {
                U legal=~(block|bit(w)|reach[0][K][w]);
                // Turn 0: Black is safe. White's king might shield it.
                U white=legal;
                if (!ca) white &= ~(x & ~behind[p][w]);
                if (!cb) white &= ~(y & ~behind[q][w]);
                if (!c) white &= ~z;
                l.legal[0][w]=white;
                // Turn 1: a black slider attacking White must be
                // obstructed by the black king on a between-square.
                U black=legal;
                if (ca && (x&bit(w))) black &= between[p][w];
                if (cb && (y&bit(w))) black &= between[q][w];
                if (c && (z&bit(w))) black=0;
                l.legal[1][w]=black;
            }
        }
    }
    auto send=[](Layer &to,const Layer::Mask &from,int mover,U path) {
        bool changed=false;
        for (int x=0;x<64;++x) if (!(path&bit(x))) {
            U added=from[x] & ~path & to.legal[1-mover][x] & ~to.seen[1-mover][x];
            changed |= added!=0;
            to.seen[1-mover][x]|=added;
        }
        return changed && !to.queued;
    };
    auto add=[&](int dest,const Layer::Mask &from,int mover,U path) {
        if (send(pool[dest],from,mover,path)) {
            pool[dest].queued=true;
            work.push_back(dest);
        }
    };
    for (const auto &entry:seeds) {
        auto &r=entry.second;
        add(index3(r.p,r.q,r.n),r.kings,ca,0);
    }
    for (size_t i=0;i<work.size();++i) {
        int key=work[i], p=key/4096, q=key/64%64, n=key%64;
        Layer &l=pool[key];
        l.queued=false;
        l.close();
        U knight=reach[c][N][n]&~(bit(p)|bit(q));
        while (knight) add(index3(p,q,pop(knight)),l.seen[c],c,0);
        auto moves=[&](int slot,int s,int o,int mover,int kind) {
            int other=atom[1-slot]+o;
            auto capture=[&](int promoted) {
                int z=64*(5*mover+promoted)+n;
                if (send(layers[index(z,other)],l.seen[mover],mover,0)) queue(z,other);
            };
            U dest=reach[mover][kind][s]&~bit(o);
            if (mover!=c && (dest&bit(n)) && !(between[s][n]&bit(o))) {
                if (kind==P && !pawnSquare(n)) {
                    for (int k=N;k<=Q;++k) capture(k);
                } else capture(kind);
            }
            if (kind==P) {
                launch(s,mover,other,c,n,l.seen[mover]);
                int d=s+forward(mover);
                if (d!=n && d!=o && pawnSquare(d))
                    add(index3(p,d,n),l.seen[mover],mover,0);
                return;
            }
            dest &= ~(bit(n)|behind[s][n]|behind[s][o]);
            while (dest) {
                int d=pop(dest);
                add(slot==0 ? index3(d,q,n) : index3(p,d,n),
                    l.seen[mover],mover,between[s][d]);
            }
        };
        moves(0,p,q,ca,ka);
        moves(1,q,p,cb,kb);
        // A king taking the knight enters the four-man graph as well.
        Layer &to=layers[index(atom[0]+p,atom[1]+q)];
        bool changed=false;
        if (c) {
            U src=reach[0][K][n], candidates=0;
            while (src) candidates |= l.seen[0][pop(src)];
            U added=candidates & to.legal[1][n] & ~to.seen[1][n];
            changed=added!=0;
            to.seen[1][n]|=added;
        } else {
            for (int w=0;w<64;++w) if (reach[0][K][n]&l.seen[1][w]) {
                U added=bit(n)&to.legal[0][w]&~to.seen[0][w];
                changed |= added!=0;
                to.seen[0][w]|=added;
            }
        }
        if (changed) queue(atom[0]+p,atom[1]+q);
    }
    std::cerr<<"Stage "<<a<<' '<<b<<' '<<c<<" visits "<<work.size()<<'\n';
}

void promoted() {
    for (int pass=0;pass<=1;++pass) for (int i=0;i<200;++i) {
        if (starts[i].empty() || ((i/2)%5!=P)!=pass) continue;
        stage(i/20,(i/2)%10,i%2,starts[i]);
    }
}
