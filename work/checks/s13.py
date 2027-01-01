"""S13, tests behind work/S13.md, with the package `chess` (python-chess). Grade G5: a program, not a proof.

  python3 work/checks/s13.py hold SECONDS
      the placements behind the wall, both holding strategies checked placement by placement, the graphs of
      quiet moves (connected, with an odd cycle), then random members with every legal move, for SECONDS.
  python3 work/checks/s13.py games > work/checks/s13_games.txt
      for each of the 36 choices of men a legal game from the initial position to the wall, no captures by
      pawns. A line holds: White bishops, White rooks, Black bishops, Black rooks | placement | turn | moves.
"""
import chess,itertools,random,sys,time
from collections import deque
WT={0:16,1:25,2:18,3:27,4:20,5:29,6:22,7:31}; BT={0:24,1:33,2:26,3:35,4:28,5:37,6:30,7:39}
light=lambda s:(s%8+s//8)%2==1
def extra(b,wb,wr,bb,br):
    """men still to be captured, by colour"""
    out={}
    for col,nb,nr in((True,wb,wr),(False,bb,br)):
        L=list(b.pieces(2,col))+list(b.pieces(5,col))
        B=list(b.pieces(3,col));good=[s for s in B if light(s)!=col] # White keeps dark, Black keeps light
        L+=[s for s in B if s not in good]
        if nb==0:L+=good
        elif not good:return None
        R=list(b.pieces(4,col))
        if len(R)<nr:return None
        out[col]=set(L);out[(col,'r')]=(R,len(R)-nr)
    return out
def play(seed,need):
    rnd=random.Random(seed);b=chess.Board();mv=[]
    def push(m):b.push(m);mv.append(m.uci())
    for u in ("e2e3","d7d5","d2d4","g7g5"):push(chess.Move.from_uci(u))
    for _ in range(600):
        e=extra(b,*need)
        if e is None or b.is_game_over():return None
        if not e[True] and not e[False] and e[(True,'r')][1]==0 and e[(False,'r')][1]==0:break
        o=not b.turn;caps=[];quiet=[]
        for m in b.legal_moves:
            if b.piece_type_at(m.from_square)==1:continue
            if b.is_capture(m):
                if m.to_square in e[o] or (e[(o,'r')][1]>0 and m.to_square in e[(o,'r')][0]):caps.append(m)
            else:quiet.append(m)
        if caps:push(rnd.choice(caps))
        elif quiet:push(rnd.choice(quiet))
        else:return None
    else:return None
    # go home, then close the wall
    home={True:lambda s:s//8<=1,False:lambda s:s//8>=5}
    for it in range(1500):
        c=b.turn;T=WT if c else BT
        men=[s for s in chess.SquareSet(b.occupied_co[c]) if b.piece_type_at(s)!=1]
        ok={x:all(home[x](s) for s in chess.SquareSet(b.occupied_co[x]) if b.piece_type_at(s)!=1) for x in(True,False)}
        done=all(b.piece_at(WT[f])==chess.Piece(1,True) and b.piece_at(BT[f])==chess.Piece(1,False) for f in range(8))
        if done and ok[True] and ok[False] and not b.is_check() and not b.castling_rights and b.ep_square is None:return mv,b
        L=[m for m in b.legal_moves if not b.is_capture(m)]
        if not L:return None
        pm=[m for m in L if b.piece_type_at(m.from_square)==1 and ((m.to_square<=T[m.from_square%8]) if c else (m.to_square>=T[m.from_square%8]))]
        qm=[m for m in L if b.piece_type_at(m.from_square)!=1]
        if ok[True] and ok[False] and pm:push(rnd.choice(pm));continue
        if ok[c]: qm2=[m for m in qm if home[c](m.to_square)]
        else:
            d=lambda s:(s//8 if c else 7-s//8)
            qm2=[m for m in qm if (d(m.to_square)<d(m.from_square) and not home[c](m.from_square))] or qm
        if qm2:push(rnd.choice(qm2))
        elif qm:push(rnd.choice(qm))
        else:return None
    return None
def main_games():
    n=0
    for need in itertools.product((0,1),(0,1,2),(0,1),(0,1,2)):
        for seed in range(20000):
            r=play(seed,need)
            if r:break
        else:sys.exit(f"no game for {need}")
        mv,b=r;t=chess.Board()
        for u in mv:
            m=chess.Move.from_uci(u);assert m in t.legal_moves;t.push(m)
        assert t.fen()==b.fen() and not t.castling_rights and t.ep_square is None
        n+=1;print("|".join((" ".join(map(str,need)),b.board_fen(),"w" if b.turn else "b"," ".join(mv))),flush=True)
    print(n,"of 36",file=sys.stderr)
def main_hold(seconds):
    T0=time.time()
    WP=[chess.parse_square(x) for x in "a3 b4 c3 d4 e3 f4 g3 h4".split()]; BP=[chess.parse_square(x) for x in "a4 b5 c4 d5 e4 f5 g4 h5".split()]
    P=chess.Piece
    def base():
        b=chess.Board(None)
        for s in WP:b.set_piece_at(s,P(1,True))
        for s in BP:b.set_piece_at(s,P(1,False))
        return b
    dark=lambda s:(s%8+s//8)%2==0
    WA=[s for s in range(64) if s//8<=1]; BA=[s for s in range(64) if s//8>=5]; HO=[chess.parse_square(x) for x in "a5 c5 e5 g5".split()]
    def confs(area,bsq,ksq,rsq):
        for k in ksq:
            for nb in (0,1):
                for bb in ([None] if nb==0 else [s for s in bsq if s!=k]):
                    free=[s for s in sorted(rsq) if s not in(k,bb)]
                    for nr in (0,1,2):
                        for r in itertools.combinations(free,nr): yield (k,bb,r)
    W=list(confs(WA,[s for s in WA if dark(s)],WA,WA)); K=list(confs(BA,[s for s in BA if not dark(s)],BA,BA))
    K2=list(confs(BA,[s for s in BA if not dark(s)],BA,BA+HO)) # Black anywhere Black may go against White's defence
    W2=list(confs(WA,[s for s in WA if dark(s)],WA,WA+[17,19,21,23])) # White anywhere, b3 d3 f3 h3 included
    print("placements",len(W),len(K),"product x2",2*len(W)*len(K),"opponent sets",len(W2),len(K2))
    def put(b,c,col):
        k,bb,r=c; b.set_piece_at(k,P(6,col))
        if bb is not None:b.set_piece_at(bb,P(3,col))
        for s in r:b.set_piece_at(s,P(4,col))
    def side(cs,col,area,wide,bcol):
        """every move of this side alone against the wall: stays in `wide` (or the opponent's pawn attack makes it illegal), attacks nothing beyond"""
        own=set(area);w=set(wide);minq=99;home=set(cs)
        for c in cs:
            b=base();put(b,c,col);b.set_piece_at(chess.A8 if col else chess.A1,P(6,not col)) if b.piece_at(chess.A8 if col else chess.A1) is None else None
            b.turn=col;q=0
            for m in b.legal_moves:
                p=b.piece_at(m.from_square);assert p.piece_type!=1 and not b.is_capture(m)
                assert m.to_square in w,(c,m)
                if p.piece_type==6: assert m.to_square in own
                if p.piece_type==3: assert m.to_square in own
                if m.to_square in own:q+=1
            att=0
            for s in [c[0]]+([c[1]] if c[1] is not None else [])+list(c[2]): att|=int(b.attacks(s))
            for s in range(64):
                if att>>s&1 and s not in w: assert (s in WP or s in BP) and (b.color_at(s)==col or (b.piece_type_at(c[0])==6 and False)),(c,chess.square_name(s))
            minq=min(minq,q)
        return minq
    print("fewest quiet moves that stay home: White",side(W,True,WA,WA+[17,19,21,23],0)," Black",side(K,False,BA,BA+HO,0))
    print("from the wider opponent sets: White",side(W2,True,WA,WA+[17,19,21,23],0)," Black",side(K2,False,BA,BA+HO,0),"%.0fs"%(time.time()-T0))
    def graph(cs,col,area):
        idx={c:i for i,c in enumerate(cs)};adj=[[] for _ in cs];own=set(area)
        for c,i in idx.items():
            b=base();put(b,c,col);b.turn=col
            for m in b.pseudo_legal_moves:
                if m.to_square not in own or b.piece_type_at(m.from_square)==1:continue
                f,t=m.from_square,m.to_square;k,bb,r=c
                n=(t,bb,r) if f==k else (k,t,r) if f==bb else (k,bb,tuple(sorted([x for x in r if x!=f]+[t])))
                adj[i].append(idx[n])
        return adj
    for nm,cs,col,area in(("White",W,True,WA),("Black",K,False,BA)):
        adj=graph(cs,col,area);col2=[None]*len(cs);comps=[]
        for s in range(len(cs)):
            if col2[s] is not None:continue
            col2[s]=0;q=deque([s]);n=0;odd=False
            while q:
                x=q.popleft();n+=1
                for y in adj[x]:
                    if col2[y] is None:col2[y]=1-col2[x];q.append(y)
                    elif col2[y]==col2[x]:odd=True
            comps.append((n,odd,(cs[s][1] is not None,len(cs[s][2]))))
        print(nm,"components (size, odd cycle, (bishop, rooks)):",comps,"%.0fs"%(time.time()-T0))
    # random members, full legality, three plies deep: opponent's every move keeps the set, the owner always has a home move, nobody ever mated or stalemated
    random.seed(13);W_,K_=set(W),set(K);W2_,K2_=set(W2),set(K2);n=0
    def read(b,col):
        k=b.king(col);bb=list(b.pieces(3,col));r=tuple(sorted(b.pieces(4,col)));return (k,bb[0] if bb else None,r)
    while time.time()-T0<seconds:
        for hold in(True,False):
            w=random.choice(W if hold else W2);k=random.choice(K2 if hold else K)
            b=base();put(b,w,True);put(b,k,False)
            for turn in(True,False):
                b.turn=turn;assert b.is_valid() or b.status()==0,(b.fen(),b.status())
                L=list(b.legal_moves);assert L and not b.is_check();good=0
                for m in L:
                    b.push(m);st=(read(b,True) in(W_ if hold else W2_)) and (read(b,False) in(K2_ if hold else K_)) and int(b.pieces(1,True))==sum(1<<s for s in WP) and int(b.pieces(1,False))==sum(1<<s for s in BP)
                    good+=st
                    if turn!=hold:assert st,(b.fen(),m)
                    b.pop()
                if turn==hold:assert good>0
                n+=1
    print("random members checked",n,"%.0fs"%(time.time()-T0))
if __name__=="__main__":
    main_games() if sys.argv[1]=="games" else main_hold(float(sys.argv[2]))
