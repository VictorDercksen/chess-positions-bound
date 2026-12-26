import numpy as np,sys
p8=np.loadtxt('out/p8_0.txt',dtype=int); N=(p8[:,4]+1).sum()
S=sum(np.fromfile('out/Z0.%d.bin'%u).reshape(11,N,16) for u in range(64))
off=np.cumsum(np.r_[0,p8[:,4]+1])[:-1]; ix={tuple(q[:3]):(o,q[4]) for q,o in zip(p8,off)}
c=np.loadtxt('../lastmove/out/cells.txt',dtype=int); T=sum(np.fromfile('../lastmove/out/L1a.%d.bin'%u).reshape(11,-1) for u in range(32))
w=0;n=0
for i,(a,b,f,m,d,v) in enumerate(c):
    if not v: continue
    o,mm=ix[a,b,f]
    for s in range(5):
        x=S[s,o+m,d];y=T[s,i]
        if y>0: w=max(w,abs(x/y-1));n+=1
        else: assert x==0
print('cells compared',n,'max rel diff',w)
