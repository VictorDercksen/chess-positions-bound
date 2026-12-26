from math import comb
from functools import lru_cache
def pred(q,r,n,u,u1,acc):
    """can u fillings (u1 of them only kinds acc, bits Q1 R2 N8) be served, leaving at least one Q or R?"""
    if q+r+n<u+1: return False
    # try all ways to serve the restricted fillings and the others
    for a in range(0,u1+1):
        for b in range(0,u1-a+1):
            c=u1-a-b
            if (a and not acc&1) or (b and not acc&2) or (c and not acc&8): continue
            Q,R,N=q-a,r-b,n-c
            if min(Q,R,N)<0: continue
            f=u-u1;f-=min(f,N)      # use knights first for the free fillings
            if Q+R-f>=1: return True
    return False
def table(u,u1,acc,Z=15):
    """V[zc][zo][q,r,n needs]: pairs of words (in C0 of length zc with pred, outside of length zo) with all needs met; W the same without pred"""
    words=lambda z:[(q,r,z-q-r,comb(z,q)*comb(z-q,r)) for q in range(z+1) for r in range(z-q+1)]
    WD=[words(z) for z in range(Z+1)];out={}
    for zc in range(0,Z+1):
        for zo in range(0,Z+1-zc):
            for nq in range(2):
                for nr in range(3):
                    for nn in range(3):
                        v=w=0
                        for q,r,n,m in WD[zc]:
                            # words outside with the remaining needs
                            t=wo(zo,max(0,nq-q),max(0,nr-r),max(0,nn-n))
                            if t:
                                w+=m*t
                                if pred(q,r,n,u,u1,acc): v+=m*t
                        out[zc,zo,nq,nr,nn]=(v,w)
    return out
@lru_cache(None)
def wo(n,q,r,k): return sum(comb(n,a)*comb(n-a,b) for a in range(q,n+1) for b in range(r,n-a+1) if n-a-b>=k)
if __name__=='__main__':
    for par in ((0,0,11),(1,0,11),(2,0,11),(3,0,11),(1,1,9),(2,1,9),(3,1,9),(2,2,9),(1,1,8)):
        T=table(*par);print(par,[ '%d:%.2f/%.2f'%(zc,min(v/w for (c,zo,a,b,d),(v,w) in T.items() if c==zc and w and zo+zc>=6),max(v/w for (c,zo,a,b,d),(v,w) in T.items() if c==zc and w and zo+zc>=6)) for zc in range(1,10)])
