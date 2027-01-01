"""S14, tests behind work/S14.md. Grade G5. No packages needed.

  python3 work/checks/s14.py SECONDS SEED
      Transcribes ChessBound/Rules.lean and tests both symmetries on random positions, most of them impossible in a
      game (several kings, pawns on the first rank, any en passant square), because the theorems speak about all
      positions. For every candidate move: legal on one side exactly when its image is, and the results match.
"""
import random,sys,time
W,BL=0,1;PN,N,BI,R,Q,K=range(6)
file=lambda s:s%8
rank=lambda s:s//8
def mk(f,r): return 8*r+f if 0<=f<8 and 0<=r<8 else None
def shift(s,d): return mk(s%8+d[0],s//8+d[1])
RD=[(1,0),(-1,0),(0,1),(0,-1)];BD=[(1,1),(1,-1),(-1,1),(-1,-1)];KD=RD+BD;ND=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
RAY={(s,d):[t for k in range(1,8) for t in [shift(s,(k*d[0],k*d[1]))] if t is not None] for s in range(64) for d in KD}
fwd=lambda c:1 if c==W else -1
def first(b,l):
    for s in l:
        if b[s] is not None:return b[s]
def attacked(b,c,t):
    has=lambda ds,k:any(shift(t,d) is not None and b[shift(t,d)]==(c,k) for d in ds)
    sl=lambda ds,k:any(first(b,RAY[t,d]) in((c,k),(c,Q)) for d in ds)
    return has(ND,N) or has(KD,K) or has([(1,-fwd(c)),(-1,-fwd(c))],PN) or sl(RD,R) or sl(BD,BI)
def safe(b,c): return all(b[s]!=(c,K) or not attacked(b,1-c,s) for s in range(64))
# position: (board tuple, turn, (wk,wq,bk,bq), ep)
ispromo=lambda x:x in(N,BI,R,Q)
def slide(b,ds,s,t):
    for d in ds:
        r=RAY[s,d]
        if t in r and all(b[x] is None for x in r[:r.index(t)]):return True
    return False
def castle(p,m):
    b,c,cr,ep=p;s,t,pr=m;h=0 if c==W else 7
    if not(rank(s)==h and file(s)==4 and rank(t)==h):return False
    e=lambda f:b[8*h+f] is None
    sf=lambda f:not attacked(b,1-c,8*h+f)
    return (file(t)==6 and cr[2*c] and e(5) and e(6) and sf(4) and sf(5)) or (file(t)==2 and cr[2*c+1] and e(1) and e(2) and e(3) and sf(4) and sf(3))
def pawn(p,m):
    b,c,cr,ep=p;s,t,pr=m;f=fwd(c)
    if not(ispromo(pr) if rank(t)==(7 if c==W else 0) else pr is None):return False
    if shift(s,(0,f))==t and b[t] is None:return True
    if rank(s)==(1 if c==W else 6) and shift(s,(0,2*f))==t and b[t] is None and shift(s,(0,f)) is not None and b[shift(s,(0,f))] is None:return True
    return t in(shift(s,(1,f)),shift(s,(-1,f))) and ((b[t] is not None and b[t][0]==1-c) or ep==t)
def pseudo(p,m):
    b,c,cr,ep=p;s,t,pr=m
    if b[s] is None or b[s][0]!=c or (b[t] is not None and b[t][0]==c):return False
    k=b[s][1]
    if k==PN:return pawn(p,m)
    if pr is not None:return False
    if k==N:return any(shift(s,d)==t for d in ND)
    if k==BI:return slide(b,BD,s,t)
    if k==R:return slide(b,RD,s,t)
    if k==Q:return slide(b,KD,s,t)
    return any(shift(s,d)==t for d in KD) or castle(p,m)
def mboard(p,m):
    b=list(p[0]);s,t,pr=m;q=b[s]
    if q is None:return tuple(b)
    o=b[t];b[s]=None;b[t]=(q[0],pr) if pr is not None else q
    if q[1]==PN and file(s)!=file(t) and o is None:b[8*rank(s)+file(t)]=None
    elif q[1]==K and file(s)==4 and file(t)==6:b[8*rank(s)+7]=None;b[8*rank(s)+5]=(q[0],R)
    elif q[1]==K and file(s)==4 and file(t)==2:b[8*rank(s)]=None;b[8*rank(s)+3]=(q[0],R)
    return tuple(b)
def legal(p,m): return pseudo(p,m) and safe(mboard(p,m),p[1])
def app(p,m):
    b,c,cr,ep=p;s,t,pr=m;T=lambda n:s==n or t==n
    ncr=(cr[0] and not T(4) and not T(7),cr[1] and not T(4) and not T(0),cr[2] and not T(60) and not T(63),cr[3] and not T(60) and not T(56))
    e=None
    if b[s]==(c,PN) and shift(s,(0,2*fwd(c)))==t and any(shift(t,d) is not None and b[shift(t,d)]==(1-c,PN) for d in((1,0),(-1,0))):e=shift(s,(0,fwd(c)))
    return (mboard(p,m),1-c,ncr,e)
mf=lambda s:s^7
fr=lambda s:s^56
def mirror(p):
    b,c,cr,ep=p;return (tuple(b[mf(s)] for s in range(64)),c,cr,None if ep is None else mf(ep))
def swap(p):
    b,c,cr,ep=p;return (tuple(None if b[fr(s)] is None else (1-b[fr(s)][0],b[fr(s)][1]) for s in range(64)),1-c,(cr[2],cr[3],cr[0],cr[1]),None if ep is None else fr(ep))
def cand(p):
    b,c=p[0],p[1]
    for s in range(64):
        if b[s] is None or b[s][0]!=c:continue
        for t in range(64):
            for pr in ((None,PN,N,BI,R,Q,K) if b[s][1]==PN and rank(t) in(0,7) or random.random()<.01 else (None,)):yield (s,t,pr)
def moves(p): return [m for m in cand(p) if legal(p,m)]
def rnd(junk):
    n=random.choice([2,3,4,6,10,16,24,32,40]) if junk else random.randint(2,20)
    b=[None]*64
    for s in random.sample(range(64),n):b[s]=(random.randint(0,1),random.choice((PN,PN,N,BI,R,Q,K) if junk else (PN,PN,PN,N,BI,R,Q)))
    if random.random()<.6:b[4]=(0,K);b[7]=(0,R);b[0]=(0,R);[b.__setitem__(x,None) for x in(1,2,3,5,6) if random.random()<.8]
    if random.random()<.6:b[60]=(1,K);b[63]=(1,R);b[56]=(1,R);[b.__setitem__(x,None) for x in(57,58,59,61,62) if random.random()<.8]
    return (tuple(b),random.randint(0,1),tuple(random.random()<.6 for _ in range(4)),random.choice((None,random.randrange(64),random.randrange(40,48),random.randrange(16,24))))
if __name__=="__main__":
    random.seed(int(sys.argv[2]));T0=time.time();n=nm=cas=ep=0
    while time.time()-T0<float(sys.argv[1]):
        p=rnd(True);q=swap(p);assert safe(p[0],p[1])==safe(q[0],q[1])
        for m in cand(p):
            m2=(fr(m[0]),fr(m[1]),m[2]);a=legal(p,m);assert a==legal(q,m2),(p,m)
            if a:
                assert swap(app(p,m))==app(q,m2),(p,m);nm+=1;cas+=castle(p,m) and p[0][m[0]][1]==K and abs(m[0]-m[1])==2;ep+=p[0][m[0]][1]==PN and m[0]%8!=m[1]%8 and p[0][m[1]] is None
        p=(p[0],p[1],(False,)*4,p[3]);q=mirror(p);assert safe(p[0],p[1])==safe(q[0],q[1])
        for m in cand(p):
            m2=(mf(m[0]),mf(m[1]),m[2]);a=legal(p,m);assert a==legal(q,m2),(p,m)
            if a:assert mirror(app(p,m))==app(q,m2),(p,m);nm+=1
        n+=1
    print("positions",n,"legal moves compared",nm,"castlings",cas,"en passant",ep)
    # transcription against known move counts
    I=[None]*64
    for f,k in enumerate((R,N,BI,Q,K,BI,N,R)):I[f]=(0,k);I[8+f]=(0,PN);I[48+f]=(1,PN);I[56+f]=(1,k)
    p0=(tuple(I),0,(True,)*4,None)
    allm=lambda p:[(s,t,pr) for s in range(64) if p[0][s] and p[0][s][0]==p[1] for t in range(64) for pr in((None,N,BI,R,Q) if p[0][s][1]==PN else (None,)) if legal(p,(s,t,pr))]
    def perft(p,d): return 1 if d==0 else sum(perft(app(p,m),d-1) for m in allm(p))
    def fen(f):
        bd,t,c,e=f.split()[:4];b=[None]*64
        for i,row in enumerate(bd.split("/")):
            x=0
            for ch in row:
                if ch.isdigit():x+=int(ch)
                else:b[8*(7-i)+x]=(0 if ch.isupper() else 1,"pnbrqk".index(ch.lower()));x+=1
        return (tuple(b),0 if t=="w" else 1,tuple(x in c for x in "KQkq"),None if e=="-" else "abcdefgh".index(e[0])+8*(int(e[1])-1))
    print("perft 3 start",perft(p0,3),"(8902)  kiwipete 2",perft(fen("r3k2r/p1ppqpb1/bn2pnp1/3PN3/1p2P3/2N2Q1p/PPPBBPPP/R3K2R w KQkq -"),2),"(2039)")
