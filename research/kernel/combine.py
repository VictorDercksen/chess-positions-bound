"""Rigorous combination. For every bin (class, n, Ew, Eb, j) find rationals c_i with sum_i c_i a_i^(o+g) g_i^h >= A(o,g,h) for all admissible (o,g,h)
(checked with exact integers), then add sum_i c_i S_i. usage: combine.py PREFIX"""
import sys,numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from collections import defaultdict
W=[(15,20,17,20),(15,20,19,20),(17,20,17,20),(17,20,19,20)]
use=[int(x) for x in sys.argv[2].split(',')] if len(sys.argv)>2 else [0,1,2,3]
S=defaultdict(lambda:[Fr(0)]*4)
for i in use:
    for l in open(f'{sys.argv[1]}_{i}.txt'):
        a=l.split(); k=tuple(map(int,a[:10])); S[k][i]=Fr(int(a[10]),W[i][1]**(k[0]+k[1])*W[i][3]**k[2])
tabs={}
def tab(rw,rb):
    if (rw,rb) not in tabs: tabs[rw,rb]=np.fromfile(f'A{rw}{rb}.bin',dtype='<u8').reshape(5,5,9,31,729,2)
    return tabs[rw,rb]
tot=Fr(0); single=Fr(0); D=1<<60; nb=0; fail=0
for k,s in S.items():
    Ro,Rg,H,rw,rb,nf,n,Ew,Eb,j=k; T=tab(rw,rb)
    pts=[];
    best={}
    for o in range(Ro+1):
        for g in range(Rg+1):
            for h in range(H+1):
                if o+g+h>n: continue
                x=T[o,g,h,n,(Ew*9+Eb)*9+j]; v=int(x[0])+(int(x[1])<<64); q=(o+g,h); best[q]=max(best.get(q,0),v)
    M=max(best.values())
    if M==0: continue
    nb+=1; qs=list(best); w=[[Fr(W[i][0],W[i][1])**q*Fr(W[i][2],W[i][3])**h for i in use] for q,h in qs]
    sv=[s[i] for i in use]; base=max(sv); f=lambda i:[1.0*float(x[i]) for x in w]
    # reference single weights (first column): c = max A/w
    c0=[max(Fr(best[q])/w[m][i] for m,q in enumerate(qs)) for i in range(len(use))]
    cand=min(c0[i]*sv[i] for i in range(len(use)) if sv[i]>0); single+=cand
    A=-np.array([[float(x) for x in r] for r in w]); b=-np.array([best[q]/M for q in qs])
    r=linprog([float(x/base) for x in sv],A_ub=A,b_ub=b,bounds=[(-1e4,1e4)]*len(use),method='highs')
    val=cand
    if r.status==0:
        c=[Fr(round(float(x)*(1<<40)),1<<40)*M for x in r.x]
        # repair: exact deficit covered by adding to one positive weight point
        d=max(max((Fr(best[q])-sum(ci*wi for ci,wi in zip(c,w[m])))/w[m][-1] for m,q in enumerate(qs)),Fr(0)); c[-1]+=d
        assert all(sum(ci*wi for ci,wi in zip(c,w[m]))>=best[q] for m,q in enumerate(qs))
        val=min(val,sum(ci*x for ci,x in zip(c,sv)))
    else: fail+=1
    assert val>=0; tot+=val
up=lambda x:-((-x.numerator)//x.denominator)
print(sys.argv[1],'bins',nb,'lp fail',fail); print(' single-weight bound',up(single),'%.5e'%float(single)); print(' combined bound     ',up(tot),'%.5e'%float(tot))
