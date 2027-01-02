// Search with one home king and at least one home rook held fixed.
// Slot x is a pawn (later possibly promoted) or the other fixed rook.
// The spare knight belongs to the right holder. The defending king or
// the opposing extra may take it to enter a four-man row.
struct Rights {
    struct State { int king, x, knight, turn; };
    static constexpr int gone=64;
    int c,r,nc;
    bool both;
    std::vector<State> todo;
    std::vector<uint8_t> seen;

    static int key(State s) { return ((s.x*65+s.knight)*64+s.king)*2+s.turn; }
    bool place(Board &b, State s) const {
        int home=4+c*56;
        auto add=[&](Man a) {
            if (b.occ & bit(a.sq)) return false;
            b.add(a);
            return true;
        };
        return add({c?s.king:home,0,K}) && add({c?home:s.king,1,K}) &&
            add({r,c,R}) && add({s.x%64,s.x/320,s.x/64%5}) &&
            (s.knight==gone || add({s.knight,nc,N}));
    }
    void push(State s) {
        if (seen[key(s)]) return;
        Board b;
        if (!place(b,s) || !b.safe(1-s.turn)) return;
        seen[key(s)]=1;
        todo.push_back(s);
    }
    void expand(State s) {
        auto [k,x,n,t]=s;
        Board b;
        if (!place(b,s)) throw std::runtime_error("Invalid queued position");
        if (t!=c) {
            U to=reach[t][K][k];
            while (to) {
                int d=pop(to);
                // Captures of the fixed pieces are outside this row.
                if (d!=n || t!=nc) push({d,x,d==n ? gone : n,1-t});
            }
        }
        if (n!=gone && t==nc) {
            U to=reach[c][N][n]&~b.occ;
            while (to) push({k,x,pop(to),1-t});
        }
        if (both || x/320!=t) return;
        int a=x%64, kind=x/64%5;
        auto go=[&](int d,int h) {
            push({k,320*t+h*64+d,d==n ? gone : n,1-t});
        };
        if (kind==P) {
            auto pawn=[&](int d) {
                if (pawnSquare(d)) go(d,P);
                else for (int h=N;h<=Q;++h) go(d,h);
            };
            int d=a+forward(t);
            if (!(b.occ&bit(d))) {
                pawn(d);
                if (relativeRank(a,t)==1 && !(b.occ&bit(d+forward(t)))) pawn(d+forward(t));
            }
            if (n!=gone && t!=nc && (reach[t][P][a]&bit(n))) pawn(n);
        } else {
            U to=reach[t][kind][a];
            while (to) {
                int d=pop(to);
                if (!(between[a][d]&b.occ) && (d!=n || t!=nc)) go(d,kind);
            }
        }
    }
    // With the pawn at home and an opposing knight still present, the
    // home side needs a mobile man to supply tempi. Keep its knight until
    // the opposing king or knight captures it, then use the five-man graph.
    void enter(int q,int king,int enemy,int turn,int friendSq) {
        struct Six { int k,n,t,f; };
        std::vector<Six> work;
        std::vector<uint8_t> vis(64*64*2*64);
        int x=q+320*c;
        auto add=[&](int k,int n,int t,int f) {
            if (f==gone) {
                push({k,x,n,t});
                return;
            }
            int id=((k*64+n)*2+t)*64+f;
            if (vis[id]) return;
            Board b;
            if (!place(b,{k,x,n,t}) || (b.occ&bit(f))) return;
            b.add({f,c,N});
            if (!b.safe(1-t)) return;
            vis[id]=1;
            work.push_back({k,n,t,f});
        };
        add(king,enemy,turn,friendSq);
        for (size_t i=0;i<work.size();++i) {
            auto [k,n,t,f]=work[i];
            if (t==c) {
                U to=reach[t][N][f];
                while (to) add(k,n,1-t,pop(to));
            } else {
                U to=reach[t][K][k];
                while (to) {
                    int d=pop(to);
                    add(d,n,1-t,d==f ? gone : f);
                }
                to=reach[t][N][n];
                while (to) {
                    int d=pop(to);
                    add(k,d,1-t,d==f ? gone : f);
                }
            }
        }
    }
    void run(int color,int rook,bool two) {
        nc=c=color; r=rook; both=two;
        todo.clear();
        seen.assign(640*65*64*2,0);
        for (int i=0;i<(both?1:16);++i) {
            int owner,castle,q,k,n,t;
            if (!(std::cin>>owner>>castle>>q>>k>>n>>t) || owner!=c || castle!=r ||
                q!=(both ? 7+56*c : (i<8 ? 8+i : 40+i)) || k<0 || k>=64 ||
                n<0 || n>=64 || t<0 || t>1)
                throw std::runtime_error("Bad right input");
            int x=both ? 320*c+64*R+q : 320*(q>=48)+q;
            push({k,x,n,t});
            if (todo.size()!=size_t(i+1)) throw std::runtime_error("Illegal seed");
        }
        for (size_t i=0;i<todo.size();++i) expand(todo[i]);
        auto first=std::move(seen);
        seen.assign(640*65*64*2,0);
        if (!both) {
            todo.clear();
            nc=1-c;
            for (int i=0;i<8;++i) {
                int owner,castle,q,k,n,t,f;
                if (!(std::cin>>owner>>castle>>q>>k>>n>>t>>f) ||
                    owner!=c || castle!=r || q!=8+40*c+i || k<0 || k>=64 ||
                    n<0 || n>=64 || t<0 || t>1 || f<0 || f>=64)
                    throw std::runtime_error("Bad six-man seed");
                enter(q,k,n,t,f);
            }
            for (size_t i=0;i<todo.size();++i) expand(todo[i]);
        }
        int total=0, reached=0;
        for (int x=0;x<640;++x) {
            if (both && x!=320*c+64*R+7+56*c) continue;
            if (x/64%5==P && !pawnSquare(x%64)) continue;
            for (int k=0;k<64;++k) for (int t=0;t<2;++t) {
                State s{k,x,gone,t};
                Board b;
                if (!place(b,s) || !b.safe(1-t)) continue;
                b.rights=both ? 3<<(2*c) : 1<<(2*c+(file(r)==0));
                bool ok=b.back(1-t,3,true), found=seen[key(s)] || first[key(s)];
                if (found && !ok) throw std::runtime_error("Forward path rejected");
                total+=ok;
                reached+=found;
                if (ok && !found) std::cerr<<"gap "<<c<<' '<<r<<' '<<x<<' '<<k<<' '<<t<<'\n';
            }
        }
        std::cout<<(both ? 2 : 1)<<' '<<c<<' '<<r<<' '<<total<<' '<<reached<<' '<<total-reached<<'\n';
    }
    static void check() {
        std::cout<<"rights owner rook candidates reached gap\n";
        Rights g;
        for (int c=0;c<2;++c) {
            g.run(c,56*c,true);
            g.run(c,56*c,false);
            g.run(c,56*c+7,false);
        }
    }
};
