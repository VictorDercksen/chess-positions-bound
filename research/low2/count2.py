# The same count with coarse symbols: O (queen or rook), N, X (queen, rook, knight), B.
import sys,time
from math import comb
from collections import defaultdict
from functools import lru_cache
M=3; NW=13; NB=13; UMAX=13; QW,QB=3,2
def sq(n): return ord(n[0])-97+8*(int(n[1])-1)
dark=lambda n:(sq(n)//8+sq(n)%8)%2==0
def syms(n):
    X=lambda c:[(c,'X')];B=lambda c:[(c,'B')];O=lambda c:[(c,'O')];Nn=lambda c:[(c,'N')]
    if n in('b1','a2'): return O(0)+Nn(0)+B(0)+Nn(1)+B(1)
    if n in('b8','a7'): return O(1)+Nn(1)+B(1)+Nn(0)+B(0)
    if n=='b2': return X(0)+B(0)+Nn(1)+[(1,'R')]
    if n=='b7': return X(1)+B(1)+Nn(0)+[(0,'R')]
    if n in('c2','b3'): return [None]+X(0)+B(0)+O(1)+B(1)
    if n in('c7','b6'): return [None]+X(1)+B(1)+O(0)+B(0)
    return [None]+X(0)+B(0)+X(1)+B(1)
order=['b1','c1','a2','a3','b8','c8','a7','a6','b2','b7','c2','b3','c7','b6']
# side state: (o, n, r, x, D, L)
IX={'O':0,'N':1,'R':2,'X':3}
F={((0,)*6,(0,)*6,0,0):1}
for n in order:
    c=0 if n in('b1','c1','a2','a3') else 1
    G=defaultdict(int)
    for s,v in F.items():
        for x in syms(n):
            t=[list(s[0]),list(s[1])]; f,p=s[2],s[3]
            if x: 
                if x[1]=='B': t[x[0]][4 if dark(n) else 5]+=1
                else: t[x[0]][IX[x[1]]]+=1
            if n in('b1','a2','b8','a7'): p=1 if x==(c,'O') else 0
            elif n in('c1','a3','c8','a6'):
                if x is None and p: f=1
                p=0
            if n in('a3','a6'):
                if not f: continue
                f=0
            if t[0][4]+t[1][4]>M or t[0][5]+t[1][5]>M: continue
            G[(tuple(t[0]),tuple(t[1]),f,p)]+=v
    F=dict(G); print(n,len(F),end='; ')
@lru_cache(None)
def f(o,x,q,r,n):
    if o: return f(o-1,x,max(0,q-1),r,n)+f(o-1,x,q,max(0,r-1),n)
    if x: return f(o,x-1,max(0,q-1),r,n)+f(o,x-1,q,max(0,r-1),n)+f(o,x-1,q,r,max(0,n-1))
    return int(q==r==n==0)
@lru_cache(None)
def Oc(i,j): return sum(comb(16,a)*comb(16,b)*comb(8,i-a)*comb(8,j-b) for a in range(17) for b in range(17) if a+b<=UMAX and 0<=i-a<=8 and 0<=j-b<=8)
print('states',sum(1 for _ in F)); E=F
tot=0;terms=0;t0=time.time(); by={}
for s,v in E.items():
    w,b=s[0],s[1]; e=0
    a=NW-sum(w); a2=NB-sum(b)
    if a<0 or a2<0: continue
    for wd in range(max(1,w[4]),M):
      for bd in range(max(1,b[4]),M+1-wd):
        for wl in range(max(1,w[5]),M):
          for bl in range(max(1,b[5]),M+1-wl):
            dw,db,lw,lb=wd-w[4],bd-b[4],wl-w[5],bl-b[5]
            x,y=a-dw-lw,a2-db-lb
            if x<0 or y<0: continue
            ff=f(w[0],w[3]+x,QW,max(0,2-w[2]),max(0,2-w[1]))*f(b[0],b[3]+y,QB,max(0,2-b[2]),max(0,2-b[1]))*comb(x+y,x)
            u=0
            for i in range(dw+db,25):
                j=a+a2-i
                if not lw+lb<=j<=24: continue
                terms+=1
                u+=Oc(i,j)*comb(i,dw)*comb(i-dw,db)*comb(j,lw)*comb(j-lw,lb)
            e+=ff*u
    by[s]=v*e; tot+=v*e
print('terms',terms,'boards',tot,'positions one pair %.4e'%(2*tot),'%.0f s'%(time.time()-t0))
z=sorted(by.values(),reverse=True); c=0
for k,x in enumerate(z):
    c+=x
    if k in (100,300,1000,2000,3000,5000,10000): print(k,'%.3f'%(c/tot),end=' ')
