"""Move generator transcribed from ChessBound/Rules.lean, written separately from the construction programs.  Position = (board tuple of 64, turn, castling frozenset, ep)."""
RO=[(1,0),(-1,0),(0,1),(0,-1)];BI=[(1,1),(1,-1),(-1,1),(-1,-1)];KD=RO+BI;KNI=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def mk(f,r): return 8*r+f if 0<=f<8 and 0<=r<8 else None
def shift(s,d): return mk(s%8+d[0],s//8+d[1])
def rayl(s,d): return [q for q in (shift(s,(k*d[0],k*d[1])) for k in range(1,8)) if q is not None]
RAYS={(s,d):rayl(s,d) for s in range(64) for d in KD}
STEP={(s,d):shift(s,d) for s in range(64) for d in KD+KNI}
def attacked(b,c,t):
    has=lambda ds,k: any(STEP[t,d] is not None and b[STEP[t,d]]==(c,k) for d in ds)
    fw=1 if c==0 else -1
    if has(KNI,'N') or has(KD,'K') or has([(1,-fw),(-1,-fw)],'P'): return True
    for ds,k in ((RO,'R'),(BI,'B')):
        for d in ds:
            for q in RAYS[t,d]:
                if b[q]:
                    if b[q]==(c,k) or b[q]==(c,'Q'): return True
                    break
    return False
def king_safe(b,c): return all(b[s]!=(c,'K') or not attacked(b,1-c,s) for s in range(64))
def pseudo(p):
    b,t,cr,ep=p;fw=1 if t==0 else -1
    for s in range(64):
        if not b[s] or b[s][0]!=t: continue
        k=b[s][1]
        if k=='P':
            ds=[]
            q=shift(s,(0,fw))
            if q is not None and not b[q]:
                ds.append(q);q2=shift(s,(0,2*fw))
                if s//8==(1 if t==0 else 6) and not b[q2]: ds.append(q2)
            for dx in (1,-1):
                q=shift(s,(dx,fw))
                if q is not None and ((b[q] and b[q][0]!=t) or ep==q): ds.append(q)
            for q in ds:
                if q//8==(7 if t==0 else 0):
                    for x in 'NBRQ': yield s,q,x
                else: yield s,q,None
        elif k in 'NK':
            for d in (KNI if k=='N' else KD):
                q=STEP[s,d]
                if q is not None and not(b[q] and b[q][0]==t): yield s,q,None
            if k=='K':
                h=0 if t==0 else 7
                if s==mk(4,h):
                    if ('k',t) in cr and not b[mk(5,h)] and not b[mk(6,h)] and not attacked(b,1-t,s) and not attacked(b,1-t,mk(5,h)): yield s,mk(6,h),None
                    if ('q',t) in cr and not b[mk(1,h)] and not b[mk(2,h)] and not b[mk(3,h)] and not attacked(b,1-t,s) and not attacked(b,1-t,mk(3,h)): yield s,mk(2,h),None
        else:
            for d in {'B':BI,'R':RO,'Q':KD}[k]:
                for q in RAYS[s,d]:
                    if b[q]:
                        if b[q][0]!=t: yield s,q,None
                        break
                    yield s,q,None
def apply(p,m):
    b,t,cr,ep=p;s,q,x=m;n=list(b);c,k=b[s];n[s]=None;n[q]=(c,x or k)
    if k=='P' and s%8!=q%8 and not b[q]: n[mk(q%8,s//8)]=None
    elif k=='K' and s%8==4 and q%8==6: n[mk(7,s//8)]=None;n[mk(5,s//8)]=(c,'R')
    elif k=='K' and s%8==4 and q%8==2: n[mk(0,s//8)]=None;n[mk(3,s//8)]=(c,'R')
    tch={s,q};R={('k',0):{4,7},('q',0):{4,0},('k',1):{60,63},('q',1):{60,56}}
    ncr=frozenset(r for r in cr if not(R[r]&tch))
    fw=1 if t==0 else -1;e=None
    if k=='P' and q==shift(s,(0,2*fw)) and any(shift(q,(d,0)) is not None and b[shift(q,(d,0))]==(1-t,'P') for d in(1,-1)): e=shift(s,(0,fw))
    return tuple(n),1-t,ncr,e
def legal(p): return [m for m in pseudo(p) if king_safe(apply(p,m)[0],p[1])]
def is_legal(p,m): return m in set(pseudo(p)) and king_safe(apply(p,m)[0],p[1])
INIT=(tuple([(0,k) for k in 'RNBQKBNR']+[(0,'P')]*8+[None]*32+[(1,'P')]*8+[(1,k) for k in 'RNBQKBNR']),0,frozenset([('k',0),('q',0),('k',1),('q',1)]),None)
def fen(p):
    out=[]
    for r in range(7,-1,-1):
        t='';e=0
        for f in range(8):
            m=p[0][8*r+f]
            if m:
                if e: t+=str(e);e=0
                t+=m[1] if m[0]==0 else m[1].lower()
            else: e+=1
        out.append(t+(str(e) if e else ''))
    return '/'.join(out)+' '+'wb'[p[1]]+' - -'
def from_fen(f):
    a=f.split();b=[None]*64
    for i,row in enumerate(a[0].split('/')):
        x=0
        for ch in row:
            if ch.isdigit(): x+=int(ch)
            else: b[8*(7-i)+x]=(0 if ch.isupper() else 1,ch.upper());x+=1
    cr=frozenset(({'K':('k',0),'Q':('q',0),'k':('k',1),'q':('q',1)}[c] for c in a[2] if c!='-'))
    return tuple(b),0 if a[1]=='w' else 1,cr,None if a[3]=='-' else (int(a[3][1])-1)*8+ord(a[3][0])-97
def perft(p,d): return 1 if d==0 else sum(perft(apply(p,m),d-1) for m in legal(p))
if __name__=='__main__':
    print([perft(INIT,d) for d in range(1,4)],'expected 20 400 8902')
    print([perft(from_fen('r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq -'),d) for d in range(1,4)],'expected 48 2039 97862')
    print([perft(from_fen('8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - -'),d) for d in range(1,5)],'expected 14 191 2812 43238')
    print([perft(from_fen('r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq -'),d) for d in range(1,4)],'expected 6 264 9467')
