import numpy as np
from scipy.optimize import linprog
T=np.fromfile('A22.bin',dtype='<u8').reshape(5,5,9,31,729,2).astype(float); T=T[...,0]+T[...,1]*2.0**64
def fit(cls,n,Ew,Eb,j,P):
    Ro,Rg,H=cls; pts=[(o,g,h) for o in range(Ro+1) for g in range(Rg+1) for h in range(H+1) if o+g+h<=n]
    A=np.array([T[o,g,h,n,(Ew*9+Eb)*9+j] for o,g,h in pts]); A0=A[0]
    if A0==0: return None
    # rough shape distribution: each slot occupied by an 'other man' with prob .75 (ray) and .4 (knight)
    from math import comb
    pr=np.array([comb(Ro,o)*.75**o*.25**(Ro-o)*comb(Rg,g)*.75**g*.25**(Rg-g)*comb(H,h)*.4**h*.6**(H-h) for o,g,h in pts])
    W=np.array([[a**(o+g)*c**h for a,c in P] for o,g,h in pts])
    r=linprog(pr@W,A_ub=-W,b_ub=-A/A0,bounds=[(-1e5,1e5)]*len(P),method='highs')
    return r.fun/(pr@A/A0)
sets={'1:(.75,.875)':[(.75,.875)],'4 old':[(a,c) for a in(.7,.8) for c in(.8,.9)],'2 .8,.9|.875':[(.8,.875),(.9,.875)],
'2 .75,.8':[(.75,.875),(.8,.875)],'2 .75,.9':[(.75,.875),(.9,.875)],'4 .8,.9|.9,1':[(a,c) for a in(.8,.9) for c in(.9,1)],'4 .75,.85|.85,.95':[(a,c) for a in(.75,.85) for c in(.85,.95)],
'6 .7,.8,.9|.85,.95':[(a,c) for a in(.7,.8,.9) for c in(.85,.95)],'9':[(a,c) for a in(.6,.75,.9) for c in(.8,.9,1)],'3 .75,.875/.9,.875/.75,1':[(.75,.875),(.9,.875),(.75,1)]}
bins=[]
for c in(4,5,6):
    for Ew in(4,5,6):
        for Eb in(4,5,6):
            for j in(1,2,3,4):
                n=14-c+Ew+Eb
                if j<=8-c: bins.append((n,Ew,Eb,j))
for nm,P in sets.items():
    out=[]
    for cls in((2,1,2),(3,2,4),(4,4,8)):
        v=[x for x in(fit(cls,*b,P) for b in bins) if x]; out.append((round(np.mean(v),4),round(max(v),4)))
    print(nm.ljust(26),out)
