import numpy as np
from scipy.optimize import linprog,minimize
L=[l.split() for l in open('blind.txt')]; T=np.array([x[0]=='S' for x in L]); D=np.array([[float(y) for y in x[1:]] for x in L]); key=np.array([tuple(x) for x in D[:,:4]]); u=np.unique(key,axis=0); N=D[:,-1]; pc=D[:,4]; F=np.stack([D[:,5]+D[:,6],D[:,7],D[:,8]+D[:,9],D[:,10]],1); ok=N>0
def X(p): return p[4]**pc*np.exp(F@np.log(np.array(p[:4])))
def loss(ps,detail=False,cv=False):
    tot=0;n=0;Z=np.stack([X(p) for p in ps],1); viol=[]
    for t in u:
        s=(key==t).all(1)&ok; S=s&T; x=Z[s]/N[s][:,None]; m=(x[T[s]]).mean(0)
        if len(ps)==1: c=1/x[:,0].min(); v=c*m[0]
        else:
            r=linprog(m*1e20,A_ub=-x*1e20,b_ub=-np.ones(s.sum()),bounds=[(None,None)]*len(ps),method='highs'); v=r.fun if r.status==0 else 9
        tot+=v*S.sum();n+=S.sum()
    return tot/n
f=lambda k:(lambda q:loss(np.exp(q).reshape(k,5)))
p0=np.log([.75,.875,.8,.9,.5]); r=minimize(f(1),p0,method='Nelder-Mead',options=dict(maxfev=500,initial_simplex=np.array([p0]+[p0+.1*np.eye(5)[i] for i in range(5)]))); print('one point',np.exp(r.x).round(4),'loss %.4f'%r.fun,flush=True)
for w in ([.75,.875,.75,.875,.5],[.75,.875,.8125,.875,.5],[.75,.875,.875,.9375,.5]): print(w,'%.4f'%loss([w]))
q=np.r_[r.x,r.x-.15]; r2=minimize(f(2),q,method='Nelder-Mead',options=dict(maxfev=500,initial_simplex=np.array([q]+[q+.12*np.eye(10)[i] for i in range(10)]))); print('two points',np.exp(r2.x).reshape(2,5).round(4),'loss %.4f'%r2.fun)
