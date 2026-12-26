"""Exact counting engine (integers).  Kinds: Q,R,N (no colour of square), B.  A 'special part' is a dict: summary -> number of ways, summary =
(k1,q1,r1,n1,k2,q2,r2,n2,dw,db,lw,lb): k = non-bishops of white/black, q,r,n = still missing Q,R,N (0..1,0..2,0..2), dw..lb = bishops on dark/light squares by colour."""
from math import comb,factorial
from functools import lru_cache
from collections import defaultdict
EMPTY=(0,1,2,2,0,1,2,2,0,0,0,0)
def add(s,c,k,dark):
    s=list(s);o=0 if c==0 else 4
    if k=='B': s[8+(0 if dark else 2)+c]+=1
    else:
        s[o]+=1;i=o+{'Q':1,'R':2,'N':3}[k]
        if s[i]: s[i]-=1
    return tuple(s)
def merge(a,b):
    r=[0]*12
    for o in (0,4):
        r[o]=a[o]+b[o]
        for i,m in ((1,1),(2,2),(3,2)): r[o+i]=max(0,a[o+i]+b[o+i]-m)
    for i in range(8,12): r[i]=a[i]+b[i]
    return tuple(r)
def ok(s): return s[8]+s[9]<=4 and s[10]+s[11]<=4
def conv(A,B):
    R=defaultdict(int)
    for x,p in A.items():
        for y,q in B.items():
            m=merge(x,y)
            if ok(m): R[m]+=p*q
    return R
def square(options,dark):
    """one square: options = list of (colour,kind) or None for empty"""
    R=defaultdict(int)
    for o in options: R[EMPTY if o is None else add(EMPTY,o[0],o[1],dark)]+=1
    return R
ALL=[(c,k) for c in (0,1) for k in 'QRNB']
@lru_cache(None)
def words(n,q,r,k):
    """words of length n over Q,R,N with at least q,r,k letters"""
    return sum(comb(n,a)*comb(n-a,b) for a in range(q,n+1) for b in range(r,n-a+1) if n-a-b>=k)
def rconv(A,B,mx=26):
    R=defaultdict(int)
    for (z,x,y),p in A.items():
        for (u,v,w),q in B.items():
            if x+v<=4 and y+w<=4 and z+u+x+v+y+w<=mx: R[z+u,x+v,y+w]+=p*q
    return R
def region(D,L): return {(z,x,y):comb(D,x)*comb(L,y)*comb(D+L-x-y,z) for x in range(min(D,4)+1) for y in range(min(L,4)+1) for z in range(D+L-x-y+1) if z+x+y<=26}
def sparse(z,x,y): return z+x+y<=5 and x<=3 and y<=3
def badwin(): return {k:v for k,v in region(6,6).items() if not sparse(*k)}
@lru_cache(None)
def bis(x,a,b):
    """x further bishops of one square colour, a white and b black already placed: number of colourings by number of white ones"""
    return tuple(comb(x,i) if a+i>=1 and b+x-i>=1 and a+b+x<=4 else 0 for i in range(x+1))
def finish(special,pos,total=26,lo=11,hi=15):
    """sum over fillings: pos[(z,x,y)] = number of position choices for z non-bishops, x dark, y light bishops on the plain squares"""
    by=defaultdict(list)
    for k,p in pos.items():
        if p: by[sum(k)].append((k,p))
    @lru_cache(None)
    def H(s):
        k1,q1,r1,n1,k2,q2,r2,n2,dw,db,lw,lb=s;men=k1+k2+dw+db+lw+lb;tot=0
        for (z,x,y),p in by[total-men]:
            X=bis(x,dw,db);Y=bis(y,lw,lb);t=0
            for i,a in enumerate(X):
                if a:
                    for j,b in enumerate(Y):
                        if b:
                            w0=k1+dw+lw+i+j
                            for z1 in range(max(0,lo-w0),min(z,hi-w0)+1): t+=a*b*comb(z,z1)*words(z1,q1,r1,n1)*words(z-z1,q2,r2,n2)
            tot+=p*t
        return tot
    return sum(v*H(s) for s,v in special.items())
