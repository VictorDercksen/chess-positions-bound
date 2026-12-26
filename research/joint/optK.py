# sample based choice of weight points: optK.py samp ring(0/1)
import sys,time
import lp4
from lp4 import *
from scipy.optimize import minimize
tab0={m:tab[0,m] for m in range(16)}
if sys.argv[2]=='1':
    for k in range(4):
        for m in range(16): v,w=tab[k,m]; s=v[:,2]==0; tab[k,m]=(v[s],w[s])
# the filter holds for M only: D keeps the full table (an earlier version filtered both, which made D look better than it is)
full0={m:tab0[m] for m in range(16)}
def Dside(T,O=None):
    keep={m:tab[0,m] for m in range(16)}
    for m in range(16): tab[0,m]=full0[m]
    try: return lp4.Dside(T,O)
    finally:
        for m in range(16): tab[0,m]=keep[m]
t0=time.time()
def nm(F,p0,step,it):
    n=len(p0); s=np.array([p0]+[[p0[j]+(step if i==j else 0) for j in range(n)] for i in range(n)])
    r=minimize(F,p0,method='Nelder-Mead',options=dict(maxfev=it,initial_simplex=s,xatol=2e-3,fatol=2e-5)); return r.x,r.fun
T=lambda p:term(1.,*np.exp(p))
no=(1.,.548,.534,.751)
def fD(p,base):
    if len(p)and np.abs(p).max()>1.8: return 9
    try: return (tot(A,Dside(base+[T(p)])[0])/ex).mean()
    except Exception: return 9
def fM(p,base):
    if np.abs(p).max()>1.8: return 9
    try: return (tot(Mside(base+[T(p)],None,range(4),[term(*no)])[0],B)/ex).mean()
    except Exception: return 9
for name,F,sts in (('D',fD,[(.5333,.5269,.7657),(.40,.416,.687),(.75,.7,.9)]),('M',fM,[(.5419,.5301,.7615),(.35,.404,.70),(.75,.7,.9)])):
    base=[]
    for s in sts:
        p,v=nm(lambda p:F(p,base),np.log(s),.1,40 if name=='M' else 60); base.append(T(p)); print(name,len(base),np.exp(p).round(4),'loss %.4f'%v,'t=%.0f'%(time.time()-t0),flush=True)
