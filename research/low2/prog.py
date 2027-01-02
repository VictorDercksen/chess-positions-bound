# Openings as programs of quiet moves: prog.py frame nw seed0 limit  -> research/low2/open/<frame><nw>.json
# A short game with all captures, then men move one after the other (tempo men on both sides).
import sys,random,json,time
from collections import deque
sys.path.insert(0,'/home/claude/wt-low2/research/low2')
import rules as RU
N,B,R,Q,K,P='NBRQKP'
IX={P:1,N:2,B:3,R:4,Q:5,K:6}
bit=lambda c,k:1<<(IX[k]+6*c)
ANY=[0x3c,0x3c<<6]
dk=lambda s:(s//8+s%8)%2==0
RD=[(1,0),(-1,0),(0,1),(0,-1)];BD=[(1,1),(1,-1),(-1,1),(-1,-1)];ND=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
def sh(s,d):
    x,y=s%8+d[0],s//8+d[1]
    return 8*y+x if 0<=x<8 and 0<=y<8 else None
def ray(s,d):
    r=[]; s=sh(s,d)
    while s is not None: r.append(s); s=sh(s,d)
    return r
RAYS={d:[ray(s,d) for s in range(64)] for d in RD+BD}
NB_=[[t for d in ND if (t:=sh(s,d)) is not None] for s in range(64)]
KB_=[[t for d in RD+BD if (t:=sh(s,d)) is not None] for s in range(64)]
PA=[[[t for dx in (1,-1) if (t:=sh(s,(dx,-1 if c==0 else 1))) is not None] for s in range(64)] for c in (0,1)]   # squares of pawns of c attacking s
def calm(A,c,k):
    """the king of colour c on k is not attacked"""
    o=1-c; n=bit(o,N); q=bit(o,Q); kb=bit(o,K); p=bit(o,P)
    for t in NB_[k]:
        if A[t]&n: return False
    for t in KB_[k]:
        if A[t]&kb: return False
    for t in PA[o][k]:
        if A[t]&p: return False
    for ds,m in ((RD,q|bit(o,R)),(BD,q|bit(o,B))):
        for d in ds:
            for t in RAYS[d][k]:
                if A[t]&m: return False
                if not A[t]&1: break
    return True
def safeT(A,T,KS):
    a,a1,ka,c,c1,kc=T
    if A[a]!=1 or A[a1]!=1 or A[c]!=1 or A[c1]!=1: return False
    for x in (a,a1):
        A[x]=bit(0,ka)
        for y in (c,c1):
            A[y]=bit(1,kc); ok=calm(A,0,KS[0]) and calm(A,1,KS[1]); A[y]=1
            if not ok: A[x]=1; return False
        A[x]=1
    return True
def hops(A,sq,k,x):
    """quiet moves on squares that are surely empty; sq: tempo squares"""
    if k==N: return [t for t in NB_[x] if A[t]==1 and t not in sq]
    if k==K: return [t for t in KB_[x] if A[t]==1 and t not in sq]
    o=[]
    for d in (RD if k==R else BD if k==B else RD+BD):
        for t in RAYS[d][x]:
            if A[t]!=1 or t in sq: break
            o.append(t)
    return o
SYM={'A':lambda s:s,'B':lambda s:8*(s//8)+7-s%8,'C':lambda s:8*(7-s//8)+s%8,'D':lambda s:63-s,'E':lambda s:8*(s%8)+s//8,
 'F':lambda s:8*(s%8)+7-s//8,'G':lambda s:8*(7-s%8)+s//8,'H':lambda s:8*(7-s%8)+7-s//8}
def mskA(n): return {0:0x40,56:0x1000,1:0x33c,8:0x33c,9:0x53c,57:0xf0c,48:0xf0c,49:0xf14,10:0xe3d,17:0xe3d,50:0xf39,41:0xf39}.get(n,0xf3d)
cells=lambda o:[o+8*j+i for j in range(4) for i in range(4)]
class Fail(Exception): pass
class S:
    def __init__(s,A,T,KS,fr,rng):
        s.A=A; s.T=T; s.K=list(KS); s.ins=[]; s.rng=rng; g=SYM[fr]
        s.w1,s.w1_,s.w2,s.w2_,s.wd,s.b1,s.b1_,s.b2,s.b2_,s.bd,s.wk,s.bk=map(g,(1,2,8,16,9,57,58,48,40,49,0,56))
        s.A0=[0]*64
        for q in range(64): s.A0[g(q)]=mskA(q)
        s.wins=[min(g(q) for q in cells(o)) for o in (4,12,20,28,36,3,11,19,27,35,18)]
    def tsq(s): return (s.T[0],s.T[1],s.T[3],s.T[4])
    def pawns(s,c): return [x for x in range(64) if s.A[x]==bit(c,P)]
    def known(s,c,kinds=(N,B,R,Q)): return [(x,k) for x in range(64) for k in kinds if s.A[x]==bit(c,k)]
    def reach(s,m,x,k,c,avoid=()):
        """squares for the man (mask m) on x, removed from A; parents"""
        A=s.A; sq=s.tsq(); par={x:None}; q=deque([x]); KS=list(s.K)
        while q:
            u=q.popleft(); hp=hops(A,sq,k,u); s.rng.shuffle(hp)
            for y in hp:
                if y in par or y in avoid: continue
                A[y]=m
                if k==K: KS[c]=y
                ok=safeT(A,s.T,KS); A[y]=1
                if ok: par[y]=u; q.append(y)
        return par
    def way(s,par,z):
        p=[]
        while par[z] is not None: p.append(z); z=par[z]
        return p[::-1]
    def move(s,x,k,goal,avoid=()):
        """a known man goes to a square of goal (list in order of preference, or set)"""
        if x in goal: return x
        c=0 if s.A[x]<128 else 1; m=s.A[x]; s.A[x]=1; par=s.reach(m,x,k,c,avoid)
        z=[y for y in par if y in goal]
        if k==B: z=[y for y in z if dk(y)==dk(x)]
        if not z: s.A[x]=m; return None
        z=min(z,key=lambda y:len(s.way(par,y))+2*s.rng.random()) if isinstance(goal,(set,frozenset)) else min(z,key=goal.index)
        s.A[z]=m
        if k==K: s.K[c]=z
        s.ins.append(('kg' if k==K else 'go',c,k,x,s.way(par,z))); return z
    def push(s,c,x):
        y=x+(8 if c==0 else -8)
        if s.A[y]!=1 or y in s.tsq() or y//8 in (0,7): return False
        s.A[x]=1; s.A[y]=bit(c,P)
        if not safeT(s.A,s.T,s.K): s.A[y]=1; s.A[x]=bit(c,P); return False
        s.ins.append(('pu',c,x,y)); return True
    def promo(s,c,x,ok,score):
        """promotion with all kinds; ok: squares where the new man may stay"""
        y=x+(8 if c==0 else -8)
        if s.A[y]!=1 or y in s.tsq(): s.why='occ'; return False
        s.A[x]=1; pars={}
        for k in (N,B,R,Q):
            s.A[y]=bit(c,k); good=safeT(s.A,s.T,s.K); s.A[y]=1
            if not good: s.A[x]=bit(c,P); s.why='safe'; return False
            pars[k]=s.reach(bit(c,k),y,k,c)
        z=[t for t in range(64) if all(t in pars[k] for k in pars) and ok(t) and dk(t)==dk(y)]
        good=[]
        for t in z:
            s.A[t]=ANY[c]
            if safeT(s.A,s.T,s.K): good.append(t)
            s.A[t]=1
        if not good: s.A[x]=bit(c,P); s.why='path' if not z else 'safe'; return False
        t=min(good,key=lambda t:score(t)+s.rng.random()); s.A[t]=ANY[c]
        s.ins.append(('pr',c,x,y,{k:s.way(pars[k],t) for k in pars},t,list(s.A))); return True
    def gwalk(s,x,c,ok,score):
        """a man of any kind goes to another square"""
        pars={}; s.A[x]=1
        for k in (N,B,R,Q): pars[k]=s.reach(bit(c,k),x,k,c)
        z=[t for t in range(64) if t!=x and all(t in pars[k] for k in pars) and ok(t) and dk(t)==dk(x)]
        if not z: s.A[x]=ANY[c]; return None
        t=min(z,key=lambda t:score(t)+s.rng.random()); s.A[t]=ANY[c]
        s.ins.append(('gw',c,x,{k:s.way(pars[k],t) for k in pars},t,list(s.A))); return t
    def retempo(s,avoid,want=None):
        """other tempo men away from the squares avoid"""
        a,a1,ka,c,c1,kc=s.T; s.A[a]=bit(0,ka); s.A[c]=bit(1,kc)
        cand=[[],[]]
        for col in (0,1):
            for x,k in s.known(col):
                for y in hops(s.A,(),k,x):
                    if want and want[col]:
                        if (x,y,k)!=want[col]: continue
                    elif x in avoid or y in avoid: continue
                    cand[col].append((x,y,k))
        for l in cand: s.rng.shuffle(l)
        for n in range(200):
            if not cand[0] or not cand[1]: break
            u=s.rng.choice(cand[0]); v=s.rng.choice(cand[1])
            if {u[0],u[1]}&{v[0],v[1]}: continue
            s.A[u[0]]=1; s.A[v[0]]=1; T=u+v
            if safeT(s.A,T,s.K):
                if T!=s.T: s.T=T; s.ins.append(('tm',)+T)
                return True
            s.A[u[0]]=bit(0,u[2]); s.A[v[0]]=bit(1,v[2])
        s.A[a]=1; s.A[c]=1; return False
def start(nw,rng):
    """a game with all captures; the kings have moved; both sides to move"""
    nb=28-nw; wc=16-nb; pr=[(0,1),(2,3),(4,5),(6,7)]; cols=[0]*wc+[1]*(4-wc); rng.shuffle(cols)
    caps=[(c,)+(p if rng.random()<.5 else p[::-1]) for c,p in zip(cols,pr)]; rng.shuffle(caps)
    fl=[[],[]]
    for c,a,f in caps: fl[c]+=[f,f]; fl[1-c].append(a)
    for c in (0,1):
        d=[dk((56 if c==0 else 0)+f) for f in fl[c]]
        if min(sum(d),len(d)-sum(d))<2: raise Fail()
    p=RU.INIT; L=[]
    def legal(p): return RU.legal(p)
    def play(x,y):
        nonlocal p
        m=[m for m in legal(p) if m[0]==x and m[1]==y and (len(m)<3 or m[2] is None)]
        if not m: raise Fail()
        p=RU.apply(p,m[0]); L.append((x,y))
    def filler(av=()):
        o=[m for m in legal(p) if p[0][m[0]][1]==N and p[0][m[1]] is None and m[1] not in av and m[0] not in av]
        if not o: raise Fail()
        m=rng.choice(o); play(m[0],m[1])
    for c,a,f in caps:
        o=1-c; s2=lambda c,x:(8+x if c==0 else 48+x); s4=lambda c,x:(24+x if c==0 else 32+x)
        for cc,x,y in ((c,s2(c,a),s4(c,a)),(o,s2(o,f),s4(o,f)),(c,s4(c,a),s4(o,f))):
            if p[1]!=cc: filler()
            play(x,y)
    kd=[False,False]
    for _ in range(12):
        if all(kd): break
        c=p[1]
        if not kd[c]:
            o=[m for m in legal(p) if p[0][m[0]][1]==K and p[0][m[1]] is None and abs(m[0]-m[1]) in (1,7,8,9)]
            if o: m=rng.choice(o); play(m[0],m[1]); kd[c]=True; continue
        filler()
    if not all(kd): raise Fail()
    # tempo men
    M=lambda b:[1 if q is None else bit(q[0],q[1]) for q in b]
    A=M(p[0]); KS=[p[0].index((c,K)) for c in (0,1)]
    c1=[(x,y,k) for x in range(64) for k in (N,R,Q,B) if A[x]==bit(0,k) for y in hops(A,(),k,x)]
    c2=[(x,y,k) for x in range(64) for k in (N,R,Q,B) if A[x]==bit(1,k) for y in hops(A,(),k,x)]
    rng.shuffle(c1); rng.shuffle(c2)
    for u in c1:
        for v in c2:
            if {u[0],u[1]}&{v[0],v[1]}: continue
            A2=list(A); A2[u[0]]=1; A2[v[0]]=1; T=u+v
            if not safeT(A2,T,KS): continue
            # a loop of three moves of the side to move, the other side toggles
            side=p[1]; w=v if side==0 else u; F=p[0]
            for s,q in enumerate(F):
                if q is None or q[0]!=side or q[1] not in (Q,K,R) or s in (T[0],T[3]): continue
                sq=(T[0],T[1],T[3],T[4]); b=list(A2); m=b[s]; b[s]=1
                def okk(z,kk=q[1]):
                    b[z]=m; k2=list(KS)
                    if kk==K: k2[side]=z
                    r=safeT(b,T,k2); b[z]=1; return r
                for y in hops(b,sq,q[1],s):
                    if not okk(y): continue
                    for z in hops(b,sq,q[1],y):
                        if z==s or not okk(z) or s not in hops(b,sq,q[1],z): continue
                        n1=len(L); t1=p[1]
                        play(s,y); play(w[0],w[1]); play(y,z); play(w[1],w[0]); play(z,s)
                        assert p[0]==F and p[1]!=t1 and not p[2] and p[3] is None
                        return caps,L,n1,t1,A2,T,KS
    raise Fail()
def solve(fr,nw,seed,verbose=0):
    rng=random.Random(seed*1000003+nw*101+ord(fr))
    for _ in range(300):
        try: st=start(nw,rng); break
        except Fail: pass
    else: raise Fail()
    caps,L,n1,t1,A2,T,KS=st
    s=S(list(A2),T,KS,fr,rng); A0list=list(A2); T0=T
    near={s.wk,s.w1,s.w2,s.wd,s.bk,s.b1,s.b2,s.bd}; retr={s.w1_,s.w2_,s.b1_,s.b2_}
    budget=[400]
    def ahead(c,x):
        r=[];y=x
        while 0<=y+(8 if c==0 else -8)<64: y+=8 if c==0 else -8; r.append(y)
        return r
    def ways():
        w=set()
        for c in (0,1):
            for x in s.pawns(c): w|=set(ahead(c,x))
        return w
    def okz(c,extra=()):
        w=near|retr|set(extra)
        return lambda t:t not in w and (ANY[c]&~s.A0[t])==0
    def kick(x,avoid):
        """the known man or king on x leaves the squares avoid"""
        m=s.A[x]
        if m in ANY:
            c=ANY.index(m); w=ways(); return s.gwalk(x,c,okz(c,avoid),lambda t:3*(t in w)) is not None
        for c in (0,1):
            for k in (N,B,R,Q,K):
                if m==bit(c,k):
                    g=set(range(64))-set(avoid)-({s.wk,s.bk} if k!=K else set())
                    return s.move(x,k,g) is not None
        return False
    def perturb(lock=()):
        budget[0]-=1
        if budget[0]<0: raise Fail()
        c=rng.randrange(2)
        if rng.random()<.25:
            l=[x for x in s.pawns(c) if x not in lock]
            if l: s.push(c,rng.choice(l))
            return
        l=[(x,k) for x,k in s.known(c) if x not in lock]
        if s.K[c] not in lock: l+=[(s.K[c],K)]*2
        if not l: return
        x,k=rng.choice(l); m=s.A[x]; s.A[x]=1; par=s.reach(m,x,k,c); s.A[x]=m
        z=[y for y in par if y!=x and y not in lock and not(k==B and dk(y)!=dk(x))]
        if z: s.move(x,k,{rng.choice(z)})
    def free(sqs,lock=()):
        """known men and tempo men leave the squares"""
        for _ in range(12):
            if set(s.tsq())&set(sqs):
                if not s.retempo(set(sqs)|set(lock)): perturb(lock); continue
            b=[x for x in sqs if s.A[x]!=1]
            if not b: return True
            x=rng.choice(b)
            if not kick(x,set(sqs)|set(lock)): perturb(lock)
        return False
    def drive(c,x,stop=None,lock=()):
        f=ahead(c,x)
        for _ in range(40):
            if stop is not None and stop(x): return x
            y=x+(8 if c==0 else -8)
            if s.A[y]!=1 or y in s.tsq():
                if s.A[y] in (bit(0,P),bit(1,P)): raise Fail()
                free([y],lock); continue
            if y//8 in (0,7):
                ww=ways(); sc=lambda t:rng.random()+(2 if t in s.wins_low else 0)+3*(t in ww)
                if s.promo(c,x,okz(c),sc): return y
                if rng.random()<.4 and not set(s.tsq())&set(lock): s.retempo(set(f)|set(lock))
                if s.why=='safe' and s.K[1-c] not in lock and rng.random()<.8:
                    k=s.K[1-c]; m=s.A[k]; s.A[k]=1; par=s.reach(m,k,K,1-c); s.A[k]=m; z=[u for u in par if u!=k]
                    if z: s.move(k,K,{rng.choice(z)}); continue
                if s.why=='path' and rng.random()<.8:
                    ex=[u for u in NB_[y]+KB_[y] if s.A[u]!=1 and u!=x and u not in lock]
                    if ex:
                        u=rng.choice(ex)
                        if s.A[u] in (bit(0,P),bit(1,P)): s.push(0 if s.A[u]<128 and s.A[u]==bit(0,P) else 1,u)
                        else: kick(u,NB_[y]+KB_[y]+[y])
                        continue
                    if set(s.tsq())&set(NB_[y]+KB_[y]): s.retempo(set(f)|set(lock)|set(NB_[y]+KB_[y])); continue
                perturb(lock)
            elif s.push(c,x): x=y
            else: perturb(lock)
        if DBG: print('drive',c,x,'T',s.T,'K',s.K); show(s.A,s.T,s.K)
        raise Fail()
    low=rng.choice(s.wins); s.wins_low=set(cells(low))
    # early promotions
    todo=[(c,x) for c in (0,1) for x in s.pawns(c) if ahead(c,x)[-1] in near]
    rng.shuffle(todo)
    while todo:
        c,x=todo.pop()
        if any(z in s.pawns(c) for z in ahead(c,x)): todo.insert(0,(c,x)); continue
        drive(c,x)
    if verbose: print('early ok',len(s.ins))
    for _ in range(30):
        l=[(c,x) for c in (0,1) for x in s.pawns(c) if x in near|retr]
        if not l: break
        l=[(c,x) for c,x in l if not any(z in s.pawns(c) for z in ahead(c,x)[:3])] or l
        c,x=rng.choice(l); drive(c,x,lambda z:z not in near|retr)
    # kings
    order=[0,1]; rng.shuffle(order); lock=set()
    for c in order:
        k=s.wk if c==0 else s.bk; e1,r1,e2,r2,d=(s.w1,s.w1_,s.w2,s.w2_,s.wd) if c==0 else (s.b1,s.b1_,s.b2,s.b2_,s.bd)
        for _ in range(60):
            if s.K[c]==k: break
            if s.A[k]!=1 or k in s.tsq(): free([k],lock); continue
            if s.move(s.K[c],K,{k},near-{k}-{e1,e2,d}) is None: perturb(lock)
        else: raise Fail()
        lock|={k}
        if rng.random()<.5: e1,r1,e2,r2=e2,r2,e1,r1
        # guards
        want=[(e1,R),(d,None),(e2,None)]
        for sq,kd in want:
            for _ in range(40):
                if s.A[sq]!=1 or sq in s.tsq():
                    got=[kk for xx,kk in s.known(c) if xx==sq and (kd is None or kk==kd) and sq not in s.tsq()]
                    if got and (s.A[sq]&~s.A0[sq])==0: break
                    free([sq],lock); continue
                if set(s.tsq())&(near|retr): s.retempo(near|retr|lock); 
                l=[(x,k2) for x,k2 in s.known(c) if x not in lock and (kd is None or k2==kd) and (bit(c,k2)&~s.A0[sq])==0]
                rng.shuffle(l)
                if not any(s.move(x,k2,{sq}) is not None for x,k2 in l): perturb(lock)
            else: raise Fail()
            lock|={sq}
        if c==0: wt=(e1,r1,R)
        else: bt=(e1,r1,R)
    if verbose: print('kings ok',len(s.ins))
    for _ in range(60):
        rr={wt[1],bt[1]}
        b=[x for x in rr if s.A[x]!=1 or x in s.tsq()]
        if b: free(b,lock); continue
        if s.retempo((),(wt,bt)): break
        perturb(lock)
    else: raise Fail()
    if s.T!=wt+bt: raise Fail()
    lock|={wt[1],bt[1]}
    # the other promotions
    while True:
        l=[(c,x) for c in (0,1) for x in s.pawns(c) if not any(z in s.pawns(c) for z in ahead(c,x))]
        if not l: break
        c,x=rng.choice(l); drive(c,x,None,lock)
    if verbose: print('promotions ok',len(s.ins))
    ts=set(s.tsq())
    for _ in range(80):
        bad=[(x,k,c) for c in (0,1) for x,k in s.known(c) if bit(c,k)&~s.A0[x]]
        if bad:
            x,k,c=bad[0]
            if s.move(x,k,{t for t in range(64) if s.A0[t]&bit(c,k) and t not in near})is None: perturb(lock)
            continue
        cn=[(sum(s.A[q]!=1 for q in cells(o)),o) for o in s.wins if not ts&set(cells(o))]; n,o=min(cn)
        if n<=C_: break
        l=[(x,k,c) for c in (0,1) for x,k in s.known(c) if x in cells(o)]
        if not l: raise Fail()
        x,k,c=rng.choice(l)
        if s.move(x,k,{t for t in range(64) if s.A0[t]&bit(c,k) and t not in near and t not in cells(o)}) is None: perturb(lock)
    else: raise Fail()
    # kinds: colours of the squares of the promotions
    for c in (0,1):
        d=[dk(i[3]) for i in s.ins if i[0]=='pr' and i[1]==c]
        if min(sum(d),len(d)-sum(d))<2: raise Fail()
    assert all(s.A[x]&~s.A0[x]==0 or x in ts for x in range(64)) 
    return {'frame':fr,'nw':nw,'caps':caps,'game':L,'n1':n1,'t1':t1,'A0':A0list,'T0':T0,'K0':KS,'ins':s.ins,'A9':s.A,'T9':s.T}
C_=6; DBG=0
def show(A,T,KS):
    o=''
    for y in range(7,-1,-1):
        for x in range(8):
            v=A[8*y+x]; ch='.' if v==1 else '?'
            for c in (0,1):
                for k in IX:
                    if v==bit(c,k): ch=k if c==0 else k.lower()
                if v==ANY[c]: ch='+' if c==0 else '-'
            if 8*y+x in (T[0],): ch='T'
            if 8*y+x in (T[3],): ch='t'
            o+=ch
        o+='\n'
    print(o)
if __name__=='__main__':
    fr,nw,lim=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]); C_=int(sys.argv[4]) if len(sys.argv)>4 else 6
    t0=time.time(); best=None; tr=0; ok=0; sd=0; why={}
    while time.time()-t0<lim:
        sd+=1
        try: r=solve(fr,nw,sd)
        except Fail as e:
            import traceback; ln=traceback.extract_tb(e.__traceback__)[1].lineno if len(traceback.extract_tb(e.__traceback__))>1 else 0; why[ln]=why.get(ln,0)+1; continue
        ok+=1; r['seed']=sd; w=sum(len(i[4]) if i[0] in('go','kg') else 8 if i[0] in('pr','gw') else 1 for i in r['ins'])
        if best is None or w<best[0]: best=(w,r)
    print(fr,nw,'tries',sd,'found',ok,'best',best and (best[0],len(best[1]['ins']),best[1]['n1']),'fail lines',sorted(why.items(),key=lambda t:-t[1])[:8])
    if best:
        r=best[1]; json.dump(r,open(f'/home/claude/wt-low2/research/low2/open/{fr}{nw}.json','w')); show(r['A9'],r['T9'],None)
