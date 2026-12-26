import sys,numpy as np
from scipy.optimize import minimize
import lp2
from lp2 import *
side=sys.argv[1]; T=int(sys.argv[2]); it=int(sys.argv[3])
st={1:[(1,.54,.53,.76)],2:[(1,.56,.56,.78),(1.1,.4,.4,.7)],3:[(1,.6,.6,.8),(1.15,.45,.45,.72),(1/1.15,.45,.45,.72)]}[T]
if len(sys.argv)>4: st=eval(sys.argv[4])
best=[9,None]
def F(p):
    q=np.exp(p).reshape(T,4); 
    if (q>1.6).any() or (q<.15).any(): return 9
    t=[term(*r) for r in q]
    try:
        v=(tot(A,Dside(t)[0])/ex).mean() if side=='D' else (tot(Mside(t)[0],B)/ex).mean()
    except Exception as e: return 9
    if v<best[0]: best[0]=v; best[1]=q.round(4).tolist()
    return v
r=minimize(F,np.log(np.array(st)).ravel(),method='Nelder-Mead',options=dict(maxfev=it,initial_simplex=None,xatol=1e-3,fatol=1e-5))
print(side,T,best,flush=True)
