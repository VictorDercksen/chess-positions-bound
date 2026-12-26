# exact unconditional pattern bound with own-rook allowance: check against parN, then rook counted
from math import comb
from functools import lru_cache
from collections import defaultdict
@lru_cache(None)
def A(N,R): # dict (k,e)->ways; R = rooks free of excess
    d=defaultdict(int)
    for b in range(11):
        mono=comb(N//2,b)+comb(N-N//2,b) if b>=2 else 0
        for s,w in ((0,comb(N,b)-mono),(1,mono)):
            if w<=0: continue
            eb=max(b-2,0)+s
            for q in range(10):
                eq=eb+max(q-1,0)
                if eq>8: break
                w1=w*comb(max(N-b,0),q)
                if not w1: continue
                for r in range(12):
                    er=eq+max(r-R,0)
                    if er>8: break
                    w2=w1*comb(max(N-b-q,0),r)
                    if not w2: continue
                    for n in range(11):
                        en=er+max(n-2,0)
                        if en>8: break
                        d[b+q+r+n,en]+=w2*comb(max(N-b-q-r,0),n)
    return dict(d)
# pawn columns
col=defaultdict(int)
import itertools
for t in itertools.product('.wb',repeat=6):
    u=m=0
    for c in t:
        if c=='w':u+=1
        elif c=='b' and u: u-=1;m+=1
    col[t.count('w'),t.count('b'),m]+=1
def mul(P,Q):
    r=defaultdict(int)
    for (a,b,m),v in P.items():
        for (c,d,e),w in Q.items():
            if a+c<9 and b+d<9: r[a+c,b+d,m+e]+=v*w
    return r
T={(0,0,0):1}
for _ in range(8): T=mul(T,col)
def patN(T,nf,occ,kw,kb,RW=2,RB=2):
    tot=0
    memo={}
    G=defaultdict(int)
    by=defaultdict(list)
    for (a,b,m),v in T.items(): by[a,b].append((m,v))
    for (a,b),ml in by.items():
        n0=64-nf-a-b; kk=(n0 if kw else 1)*(n0-kw if kb else 1); N=n0-kw-kb; x=occ+kw+kb
        # h[s] = number with k+l+e+f = s
        if (N,a,b) not in memo:
            h=defaultdict(int)
            W=A(N,RW)
            inner={}
            for (k,e),w in W.items():
                if a+e>8: continue
                if k not in inner:
                    d=defaultdict(int)
                    for (l,f),z in A(N-k,RB).items():
                        if b+f<=8: d[l+f]+=z
                    inner[k]=d
                for s,z in inner[k].items(): h[s+k+e]+=w*z
            memo[N,a,b]=h
        h=memo[N,a,b]
        for m,v in ml:
            L=40+m-x-2*(a+b)
            tot+=v*kk*sum(z for s,z in h.items() if s<=L)
    return tot
if __name__=='__main__':
    v2=patN(T,2,2,1,0); print(v2)
    # black castles: black rook forced
    print('v2 rook %.4g'%patN(T,2,2,1,0,2,1))
    print('v3 %.4g rook2 %.4g'%(patN(T,3,3,1,0),patN(T,3,3,1,0,2,0)))
    a1=patN(T,2,2,1,0,2,1); a2=patN(T,2,2,0,1,1,2); b1=patN(T,3,3,1,0,2,1); b2=patN(T,3,3,0,1,1,2)
    print(a1,a2,b1,b2, 2*(2*(a1+a2)+b1+b2), '%.4g'%(2*(2*(a1+a2)+b1+b2)))
