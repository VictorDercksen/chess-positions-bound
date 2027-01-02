# size of the classes: est.py variant U m qw qb NW
import sys
from functools import lru_cache
from math import comb
from collections import defaultdict
var=sys.argv[1];U,m,qw,qb,NW=map(int,sys.argv[2:7]);NB=28-2-NW
rw,nw,rb,nb=map(int,sys.argv[7:11]) if len(sys.argv)>7 else (2,2,2,2)
def cl(x,e): return {48:0,4:1,16:2,52:3,8:4 if e else 5,3072:6,256:7,1024:8,3328:9,512:10 if e else 11,1:99}[x]
O,N,R,X,B=(48,3072),(4,256),(16,1024),(52,3328),(8,512)
edge=lambda a:[O[a],N[a],B[a],N[1-a],B[1-a]]
second=[1,X[0],B[0],X[1],B[1]]
diag=lambda a:[X[a],B[a],N[1-a],R[1-a]]
nk={'x':lambda a:[1,X[a]],'full':lambda a:[1,X[a],B[a],O[1-a],B[1-a]]}[var]
inc=lambda o:sum(128**cl(x,e) for x,e in o if x!=1)
def it4(a,e1,e2):
    r=defaultdict(int)
    for p in edge(a):
        for q in second:
            for u in edge(a):
                for v in second:
                    if (p==O[a] and q==1) or (u==O[a] and v==1): r[inc([(p,e1),(q,e2),(u,e1),(v,e2)])]+=1
    return r
def one(l,e):
    r=defaultdict(int)
    for x in l: r[inc([(x,e)])]+=1
    return r
its=[it4(0,0,1),it4(1,1,0),one(diag(0),1),one(diag(1),0),one(nk(0),0),one(nk(0),0),one(nk(1),1),one(nk(1),1)]
S={0:1}
for it in its:
    T=defaultdict(int)
    for s,v in S.items():
        for i,w in it.items(): T[s+i]+=v*w
    S=T
prs=[(a,b) for a in range(1,m) for b in range(1,m) if a+b<=m]
@lru_cache(None)
def fk(o,x,q,r,n):
    if o: return fk(o-1,x,max(0,q-1),r,n)+fk(o-1,x,q,max(0,r-1),n)
    if x: return fk(o,x-1,max(0,q-1),r,n)+fk(o,x-1,q,max(0,r-1),n)+fk(o,x-1,q,r,max(0,n-1))
    return int(q==r==n==0)
@lru_cache(None)
def Oc(i,j): return sum(comb(16,a)*comb(16,b)*comb(8,i-a)*comb(8,j-b) for a in range(min(16,i)+1) for b in range(min(16,j)+1) if a+b<=U)
@lru_cache(None)
def Zz(dw,db,lw,lb,N): return sum(Oc(i,N-i)*comb(i,dw)*comb(max(0,i-dw),db)*comb(N-i,lw)*comb(max(0,N-i-lw),lb) for i in range(min(24,N)+1) if N-i<=24)
def H(st):
    d=[st//128**k%128 for k in range(12)]; t=0
    for a,b in prs:
        if d[4]>a or d[10]>b: continue
        for u,v in prs:
            sw=sum(d[:4])+a+u; sb=sum(d[6:10])+b+v
            if d[5]>u or d[11]>v or sw>NW or sb>NB: continue
            x,y=NW-sw,NB-sb; dw,db,lw,lb=a-d[4],b-d[10],u-d[5],v-d[11]
            t+=Zz(dw,db,lw,lb,dw+db+lw+lb+x+y)*comb(x+y,x)*fk(d[0],d[3]+x,qw,max(0,rw-d[2]),max(0,nw-d[1]))*fk(d[6],d[9]+y,qb,max(0,rb-d[8]),max(0,nb-d[7]))
    return t
L=[(v*H(s),s) for s,v in S.items()]; t=sum(x for x,_ in L); nz=sum(x>0 for x,_ in L)
L.sort(reverse=True); c=0; o=[]
for k,(x,_) in enumerate(L):
    c+=x
    if k+1 in (5000,10000,20000,40000,80000): o.append((k+1,round(c/t,3)))
print(sys.argv[1:],'states',len(S),nz,'positions %.4e'%(2*t),o)
