"""independent Monte Carlo check of count0.py"""
import numba as nb,numpy as np
from math import comb
@nb.njit
def run(N,seed):
    np.random.seed(seed);hit=0;capa=np.array([1,8,9,57,48,49]);m=np.array([2,16,18,58,40,42]);fr=np.array([s for s in range(64) if s not in (0,56,1,8,9,57,48,49)])
    b=np.zeros(64,np.int64)
    for it in range(N):
        b[:]=-1;cnt=np.zeros((2,5),np.int64);good=True;sl=[False]*6
        for i in range(6):
            c=0 if i<3 else 1;orth=i%3<2;j=np.random.randint(6)
            if j<4: col=c;k=j;sl[i]=(k==0 or k==(1 if orth else 3))
            else: col=1-c;k=2 if j==4 else (3 if orth else 1)
            b[capa[i]]=col*4+k
        f=fr.copy()
        for i in range(20):
            j=np.random.randint(i,56);f[i],f[j]=f[j],f[i];b[f[i]]=np.random.randint(8)
        for s in range(64):
            if b[s]>=0:
                c=b[s]//4;k=b[s]%4;cnt[c,(3+(s%8+s//8)%2) if k==3 else k]+=1
        nw=cnt[0].sum()
        if nw<11 or nw>15: continue
        for c in range(2):
            if cnt[c,0]<1 or cnt[c,1]<2 or cnt[c,2]<2 or cnt[c,3]<1 or cnt[c,4]<1: good=False
        if not good or cnt[0,3]+cnt[1,3]>4 or cnt[0,4]+cnt[1,4]>4: continue
        if b[17]==6 or b[10]==6 or b[41]==2 or b[50]==2: continue
        ga=False;gb=False
        for i in range(3):
            if sl[i] and b[m[i]]<0: ga=True
            if sl[i+3] and b[m[i+3]]<0: gb=True
        if not(ga and gb): continue
        ok=False
        for y0 in (0,4):
            n=d=l=0
            for y in range(y0,y0+4):
                for x in range(5,8):
                    s=y*8+x
                    if b[s]>=0:
                        n+=1
                        if b[s]%4==3:
                            if (x+y)%2==0: d+=1
                            else: l+=1
            if n<=5 and d<=3 and l<=3: ok=True
        if ok: hit+=1
    return hit
N=40_000_000;h=run(N,5);T=2*6**6*comb(56,20)*8**20;p=h/N;print('MC %.5e +- %.1e'%(T*p,T*(p*(1-p)/N)**.5),h)
