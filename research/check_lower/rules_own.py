# own implementation of ChessBound/Rules.lean, written from the Lean text. pieces: (color 0/1, kind in PNBRQK); board = list of 64
DR=[(1,0),(-1,0),(0,1),(0,-1)];DB=[(1,1),(1,-1),(-1,1),(-1,-1)];KD=DR+DB
KN=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def mk(f,r): return 8*r+f if 0<=f<8 and 0<=r<8 else None
def sh(s,d): return mk(s%8+d[0],s//8+d[1])
def ray(s,d): return [x for x in (sh(s,(k*d[0],k*d[1])) for k in range(1,8)) if x is not None]
RAY={(s,d):ray(s,d) for s in range(64) for d in KD}
def fwd(c):return 1 if c==0 else -1
def first(b,l):
    for s in l:
        if b[s] is not None:return b[s]
def attacked(b,c,t):
    def has(ds,k):return any(sh(t,d) is not None and b[sh(t,d)]==(c,k) for d in ds)
    def sl(ds,k):return any(first(b,RAY[t,d]) in((c,k),(c,'Q')) for d in ds)
    return has(KN,'N') or has(KD,'K') or has([(1,-fwd(c)),(-1,-fwd(c))],'P') or sl(DR,'R') or sl(DB,'B')
def kingsafe(b,c):return all(b[s]!=(c,'K') or not attacked(b,1-c,s) for s in range(64))
class Pos:
    __slots__=('b','t','cr','ep')
    def __init__(s,b,t,cr,ep):s.b=b;s.t=t;s.cr=cr;s.ep=ep
def initial():
    b=[None]*64
    for f,k in enumerate('RNBQKBNR'):b[f]=(0,k);b[56+f]=(1,k);b[8+f]=(0,'P');b[48+f]=(1,'P')
    return Pos(b,0,(True,)*4,None)
def slide(b,ds,s,t):
    for d in ds:
        r=RAY[s,d]
        if t in r and all(b[x] is None for x in r[:r.index(t)]):return True
    return False
def castle(p,s,t):
    c=p.t;h=0 if c==0 else 7
    if s!=mk(4,h) or t//8!=h:return False
    kr,qr=(p.cr[0],p.cr[1]) if c==0 else (p.cr[2],p.cr[3]); e=lambda f:p.b[mk(f,h)] is None; a=lambda f:not attacked(p.b,1-c,mk(f,h))
    return (t%8==6 and kr and e(5) and e(6) and a(4) and a(5)) or (t%8==2 and qr and e(1) and e(2) and e(3) and a(4) and a(3))
def pseudo(p,s,t,pr):
    q=p.b[s]
    if q is None or q[0]!=p.t:return False
    c,k=q;b=p.b
    if b[t] is not None and b[t][0]==c:return False
    if k=='P':
        if (pr in('N','B','R','Q')) if t//8==(7 if c==0 else 0) else pr is None: pass
        else:return False
        f=fwd(c)
        if sh(s,(0,f))==t and b[t] is None:return True
        if s//8==(1 if c==0 else 6) and sh(s,(0,2*f))==t and b[t] is None and b[sh(s,(0,f))] is None:return True
        return t in(sh(s,(1,f)),sh(s,(-1,f))) and ((b[t] is not None and b[t][0]==1-c) or p.ep==t)
    if pr is not None:return False
    if k=='N':return any(sh(s,d)==t for d in KN)
    if k=='B':return slide(b,DB,s,t)
    if k=='R':return slide(b,DR,s,t)
    if k=='Q':return slide(b,KD,s,t)
    return any(sh(s,d)==t for d in KD) or castle(p,s,t)
def moveboard(p,s,t,pr):
    b=list(p.b);q=b[s];emp=p.b[t] is None;b[s]=None;b[t]=(q[0],pr) if pr else q
    if q[1]=='P' and s%8!=t%8 and emp:b[mk(t%8,s//8)]=None
    elif q[1]=='K' and s%8==4 and t%8==6:b[mk(7,s//8)]=None;b[mk(5,s//8)]=(q[0],'R')
    elif q[1]=='K' and s%8==4 and t%8==2:b[mk(0,s//8)]=None;b[mk(3,s//8)]=(q[0],'R')
    return b
def legal(p,s,t,pr=None):
    if not pseudo(p,s,t,pr):return None
    b=moveboard(p,s,t,pr)
    if not kingsafe(b,p.t):return None
    tc=lambda n:s==n or t==n
    w,x,y,z=p.cr
    cr=(w and not tc(4) and not tc(7),x and not tc(4) and not tc(0),y and not tc(60) and not tc(63),z and not tc(60) and not tc(56))
    ep=None;f=fwd(p.t)
    if p.b[s]==(p.t,'P') and sh(s,(0,2*f))==t and any(sh(t,d) is not None and p.b[sh(t,d)]==(1-p.t,'P') for d in((1,0),(-1,0))):ep=sh(s,(0,f))
    return Pos(b,1-p.t,cr,ep)
def gen(p):
    for s in range(64):
        if p.b[s] and p.b[s][0]==p.t:
            for t in range(64):
                for pr in((None,'N','B','R','Q') if p.b[s][1]=='P' and t//8 in(0,7) else (None,)):
                    q=legal(p,s,t,pr)
                    if q:yield q
def perft(p,d):return 1 if d==0 else sum(perft(q,d-1) for q in gen(p))
def fen(f):
    a=f.split();b=[None]*64
    for i,row in enumerate(a[0].split('/')):
        x=0
        for ch in row:
            if ch.isdigit():x+=int(ch)
            else:b[8*(7-i)+x]=(0 if ch.isupper() else 1,ch.upper());x+=1
    return Pos(b,0 if a[1]=='w' else 1,tuple(c in a[2] for c in'KQkq'),None)
if __name__=='__main__':
    print([perft(initial(),d) for d in(1,2,3)],'expect 20 400 8902')
    print([perft(fen('r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq -'),d) for d in(1,2)],'expect 48 2039')
    print([perft(fen('8/2p5/3p4/KP5r/1R3p1k/8/4P1P1/8 w - -'),d) for d in(1,2,3)],'expect 14 191 2812')
    print([perft(fen('r3k2r/Pppp1ppp/1b3nbN/nP6/BBP1P3/q4N2/Pp1P2PP/R2Q1RK1 w kq -'),d) for d in(1,2)],'expect 6 264')
