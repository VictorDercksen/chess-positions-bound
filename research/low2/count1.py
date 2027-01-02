# Exact size of the family for the kings a1, a8 (number of boards; times 2 for the side to move).
import sys,time
from math import comb
from collections import defaultdict
from functools import lru_cache
M=3; NW=13; NB=13; UMAX=13
QW,QB=3,2          # queens needed (two or one are fixed by the opening)
O=lambda c:[(c,'Q'),(c,'R')]
own=lambda c:O(c)+[(c,'N'),(c,'B')]
al=[(c,k) for c in (0,1) for k in 'QRNB']
def sq(n): return ord(n[0])-97+8*(int(n[1])-1)
dark=lambda n:(sq(n)//8+sq(n)%8)%2==0
E0=[None]
allow={'b1':own(0)+[(1,'N'),(1,'B')],'a2':own(0)+[(1,'N'),(1,'B')],'b2':own(0)+[(1,'N'),(1,'R')],
 'b8':own(1)+[(0,'N'),(0,'B')],'a7':own(1)+[(0,'N'),(0,'B')],'b7':own(1)+[(0,'N'),(0,'R')],
 'c1':E0+al,'a3':E0+al,'c8':E0+al,'a6':E0+al,
 'c2':E0+[x for x in al if x!=(1,'N')],'b3':E0+[x for x in al if x!=(1,'N')],'c7':E0+[x for x in al if x!=(0,'N')],'b6':E0+[x for x in al if x!=(0,'N')]}
order=['b1','c1','a2','a3','b2','c2','b3','b8','c8','a7','a6','b7','c7','b6']
# state: per side (q,r,n capped, D, L, number), tempo flag / pending
def add(s,c,k,d):
    s=[list(s[0]),list(s[1])]+list(s[2:]); t=s[c]; cap=(QW if c==0 else QB,2,2)
    if k=='B': t[3 if d else 4]+=1
    else: i='QRN'.index(k); t[i]=min(cap[i],t[i]+1)
    t[5]+=1
    return (tuple(s[0]),tuple(s[1]))+tuple(s[2:])
F={((0,0,0,0,0,0),(0,0,0,0,0,0),0,0):1}
nodes=0
for n in order:
    c=0 if n in('b1','c1','a2','a3') else 1
    G=defaultdict(int)
    for s,v in F.items():
        fl,pend=s[2],s[3]
        for x in allow[n]:
            t=s if x is None else add(s,x[0],x[1],dark(n))
            f,p=fl,pend
            if n in('b1','a2','b8','a7'): p=1 if x in O(c) else 0
            elif n in('c1','a3','c8','a6'):
                if x is None and p: f=1
                p=0
            if n=='a3' or n=='a6':
                if not f: continue
                f=0
            if t[0][3]+t[1][3]>M or t[0][4]+t[1][4]>M: continue
            G[(t[0],t[1],f,p)]+=v
    F=dict(G); nodes+=len(F); print(n,len(F),end='; ')
print('nodes',nodes)
@lru_cache(None)
def f(m,q,r,n):
    if m==0: return int(q==r==n==0)
    return f(m-1,max(0,q-1),r,n)+f(m-1,q,max(0,r-1),n)+f(m-1,q,r,max(0,n-1))
@lru_cache(None)
def Oc(i,j): return sum(comb(16,a)*comb(16,b)*comb(8,i-a)*comb(8,j-b) for a in range(17) for b in range(17) if a+b<=UMAX and 0<=i-a<=8 and 0<=j-b<=8)
tot=0;terms=0
E=defaultdict(int)
for s,v in F.items():
    w,b=s[0],s[1]; E[(NW-w[5],QW-w[0],2-w[1],2-w[2],w[3],w[4],NB-b[5],QB-b[0],2-b[1],2-b[2],b[3],b[4])]+=v
print('classes',len(E))
@lru_cache(None)
def Ty(w,b):
    global terms
    a,q,r,n,D,L=w; a2,q2,r2,n2,D2,L2=b; t=0
    for i in range(0,25):
        j=a+a2-i
        if not 0<=j<=24: continue
        o=Oc(i,j); u=0
        if not o: continue
        for dw in range(max(0,1-D),M+1):
            for db in range(max(0,1-D2),M+1-D-D2-dw):
                for lw in range(max(0,1-L),M+1):
                    for lb in range(max(0,1-L2),M+1-L-L2-lw):
                        x,y=a-dw-lw,a2-db-lb
                        if x<0 or y<0 or dw+db>i or lw+lb>j: continue
                        terms+=1
                        u+=comb(i,dw)*comb(i-dw,db)*comb(j,lw)*comb(j-lw,lb)*comb(x+y,x)*f(x,q,r,n)*f(y,q2,r2,n2)
        t+=o*u
    return t
t0=time.time()
for e,v in E.items(): tot+=v*Ty(e[:6],e[6:])
print('terms',terms,'boards',tot,'positions one pair %.4e'%(2*tot),'%.0f s'%(time.time()-t0))
