from lp4 import *
from scipy.optimize import minimize
import time
def nm(F,p0,step,it):
    n=len(p0); s=np.array([p0]+[[p0[j]+(step if i==j else 0) for j in range(n)] for i in range(n)])
    r=minimize(F,p0,method='Nelder-Mead',options=dict(maxfev=it,initial_simplex=s,xatol=1e-3,fatol=1e-5)); return r.x,r.fun
t0=time.time()
fD=lambda p:(tot(A,Dside([term(*np.exp(p))])[0])/ex).mean()
fM=lambda p:(tot(Mside([term(*np.exp(p))])[0],B)/ex).mean()
pD_,vD=nm(fD,np.log(bD),.06,70); print('D1',np.exp(pD_).round(4),vD,time.time()-t0,flush=True)
pM_,vM=nm(fM,np.log(bM),.06,70); print('M1',np.exp(pM_).round(4),vM,time.time()-t0,flush=True)
tD1=term(*np.exp(pD_)); tM1=term(*np.exp(pM_))
def gD(p):
    if np.abs(p).max()>1.6: return 9
    try: return (tot(A,Dside([tD1,term(*np.exp(p))])[0])/ex).mean()
    except Exception: return 9
def gM(p):
    if np.abs(p).max()>1.6: return 9
    try: return (tot(Mside([tM1,term(*np.exp(p))],None,range(4),[tM1])[0],B)/ex).mean()
    except Exception: return 9
for st in ((1,.37,.37,.62),(1.2,.45,.4,.62)):
    p,v=nm(gD,np.log(st),.12,70); print('D2',np.exp(p).round(4),v,time.time()-t0,flush=True)
for st in ((1,.37,.37,.62),(.8,.6,.55,.8)):
    p,v=nm(gM,np.log(st),.12,70); print('M2',np.exp(p).round(4),v,time.time()-t0,flush=True)
