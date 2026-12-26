import numpy as np
from scipy.optimize import minimize
L=[l.split() for l in open('../joint/blind.txt') if l[0]=='S']; D=np.array([[float(y) for y in x[1:]] for x in L]); key=[tuple(int(y) for y in x[:4]) for x in D]
u=sorted(set(key)); 
import os,subprocess
if not os.path.exists('Nbar.bin'): subprocess.run('./dump',input=''.join('%d %d %d %d 1\n'%t for t in u),text=True)
N=np.fromfile('Nbar.bin').reshape(len(u),2,50625); lN=np.log(np.maximum(N,1e-300)).reshape(len(u),-1)
v=np.arange(225); f=np.stack([v//45,v//9%5,v%9],1); F7=np.zeros((2,225,225,7)); F7[:,:,:,3:6]=f[None,:,None,:]; F7[:,:,:,0:3]=f[None,None,:,:]; F7[1,:,:,6]=1; F7=F7.reshape(-1,7)
S=[np.array([D[i] for i in range(len(D)) if key[i]==t]) for t in u]; cnt=np.array([len(s) for s in S])
import collections
tot={}  # weights of tuples: share in set
ws=np.array([1.0]*len(u))
try:
    c1={tuple(int(y) for y in l.split()[:4]):float(l.split()[6]) for l in open('c1.txt')}
    ws=np.array([c1[t] for t in u])
except Exception as e: print(e)
def loss(lw,detail=False):
    lw=np.asarray(lw); lc=(lN-F7@lw).max(1); r=[]
    for s,c in zip(S,lc):
        g=np.c_[s[:,5:11],s[:,4]]; ok=s[:,-1]>0; r.append(np.mean(np.exp(c+g[ok]@lw)/s[ok,-1]))
    r=np.array(r); return r if detail else (r*ws).sum()/ws.sum()
def ex(p): return [p[0],p[0],p[1],p[2],p[2],p[3],p[4]]
if __name__=='__main__':
    p=np.log([.75,.875,.90625,.953125,.875]); print('joint weights',loss(ex(p)))
    def nm(f,x0,st,n): return minimize(f,x0,method='Nelder-Mead',options=dict(maxfev=n,initial_simplex=np.array([x0]+[x0+st*e for e in np.eye(len(x0))]),xatol=1e-4,fatol=1e-6))
    r=nm(lambda q:loss(ex(q)),p,.04,200); print('5 par',np.exp(r.x).round(4),r.fun)
    q=np.array(ex(r.x)); r=nm(loss,q,.04,350); print('7 par',np.exp(r.x).round(4),r.fun)
