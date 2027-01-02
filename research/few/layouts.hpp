// Print nonempty rows in the coordinates of Chess.Few.Four.Layout.
// The two non-kings are in square order. The low six index bits give
// the side-to-move king, so a row is 64 words (low word first).
void layouts(int rightsCount) {
    if (rightsCount!=0 && rightsCount!=1)
        throw std::invalid_argument("expected --layouts 0 or --layouts 1");
    for (int j=rightsCount ? 0 : -1;j<(rightsCount ? 4 : 0);++j) {
        int flags=j<0 ? 0 : 1<<j;
        int home=j<0 ? -1 : 4+56*(j/2);
        int rook=j<0 ? -1 : rookHome[j];
        #pragma omp parallel for ordered schedule(dynamic)
        for (int s=0;s<64;++s) {
            std::ostringstream rows;
            for (int d=s+1;d<64;++d) {
                if (flags && (s==home || d==home || (s!=rook && d!=rook))) continue;
                for (int a=0;a<10;++a) for (int b=0;b<10;++b) {
                    if ((a%5==P && !pawnSquare(s)) || (b%5==P && !pawnSquare(d))) continue;
                    if (flags && (s==rook ? a : b)!=5*(j/2)+R) continue;
                    for (int t=0;t<2;++t) {
                        U mask[64]{};
                        bool nonempty=false;
                        for (int y=0;y<64;++y) {
                            if (flags && t!=j/2 && y!=home) continue;
                            if (y==s || y==d) continue;
                            U possible=~(bit(s)|bit(d)|bit(y)|reach[t][K][y]);
                            if (flags && t==j/2) possible &= bit(home);
                            while (possible) {
                                int x=pop(possible);
                                Board board;
                                board.add({t?y:x,0,K});
                                board.add({t?x:y,1,K});
                                board.add({s,a/5,a%5});
                                board.add({d,b/5,b%5});
                                board.rights=flags;
                                if (!board.safe(1-t) || !board.back(1-t,3,true)) continue;
                                mask[y]|=bit(x);
                                nonempty=true;
                            }
                        }
                        if (!nonempty) continue;
                        rows<<t<<' '<<flags<<' '<<s<<' '<<d<<' '<<a<<' '<<b;
                        for (U word:mask) rows<<' '<<word;
                        rows<<'\n';
                    }
                }
            }
            #pragma omp ordered
            std::cout<<rows.str();
        }
    }
}
