import numpy as np, sys
from scipy.optimize import linprog
R=np.dtype([('i','<i4',9),('c','<f8',9)]); Tb=np.fromfile('wtab.bin',dtype=R)
S=np.loadtxt('samp_L1.txt'); I=S[:,:17].astype(int); A=S[:,17:26]; B=S[:,26:35]; N=len(S)
pM,pD,f,mM,mD=I[:,:5].T; CD=I[:,5:11]; CM=np.concatenate([I[:,11:13],0*I[:,:1],I[:,13:16]],1); pc=I[:,16]
tab={}
for ty,k in((0,0),(1,0),(1,1),(1,2),(1,3)):
    s=Tb[(Tb['i'][:,0]==ty)&(Tb['i'][:,1]==k)]
    for m in range(16):
        q=s[s['i'][:,2]==m]; tab[ty,k,m]=(q['i'][:,3:9],q['c'])
def tot(A,B):
    dA=np.diff(np.concatenate([np.zeros((N,1)),A],1),axis=1); cap=40+f-(2+pM+pD+mM+mD)-pM-pD; t=np.zeros(N)
    for e in range(9):
        lim=np.minimum(8-pD,cap-e); ok=(e<=8-pM)&(e<=cap)&(lim>=0)
        t+=np.where(ok,dA[:,e]*B[np.arange(N),np.maximum(lim,0)],0)
    return t
ex=tot(A,B)
def wprod(T,C): return np.exp(C@np.log(np.array(T)).T) # n x t
def fit(T,ty,k,m,cls,ms=range(16),mult=None):
    C=np.zeros((16,9,len(T)))
    for mm in ms:
        v,w=tab[ty,k,mm]
        if len(v)==0: continue
        sel=(m==mm)&(mult if mult is not None else True); key={}
        u,c=np.unique(cls[sel],axis=0,return_counts=True) if sel.any() else (np.zeros((0,6),int),[])
        for x,y in zip(u,c): key[tuple(x)]=y
        X=wprod(T,v); wt=np.array([key.get(tuple(x),0)+1e-4 for x in v])
        for E in range(9):
            ww=w[:,E]; pos=ww>0
            if not pos.any(): continue
            Rm=np.where(pos[:,None],X/np.where(pos,ww,1)[:,None],X/ww.max()); 
            # cutting plane
            sc=ww.max(); Rm=Rm*sc; ob=(wt[pos,None]*Rm[pos]).sum(0); ob=ob/ob.max()
            act=np.unique(np.concatenate([np.argsort(-wt)[:40],np.arange(0,len(v),max(1,len(v)//60))]))
            for it in range(60):
                r=linprog(ob,A_ub=-Rm[act],b_ub=-(pos[act]*1.),bounds=[(-1e4,1e4)]*len(T),method='highs')
                if r.status!=0: raise Exception(r.message)
                sl=Rm@r.x-pos; bad=np.argsort(sl)[:20]; bad=bad[sl[bad]<-1e-7]
                if len(bad)==0: break
                act=np.union1d(act,bad)
            C[mm,E]=r.x*sc+0
            C[mm,E,0]*=1; 
    return C
def apply(T,C,m,cls): return np.einsum('net,nt->ne',C[m],wprod(T,cls))
def Dside(T,ms=range(16)): C=fit(T,0,0,mD,CD,ms); return apply(T,C,mD,CD),C
def Mside(T,ms=range(16)):
    Cs=[fit(T,1,0,mM,CM,ms)]; r=apply(T,Cs[0],mM,CM); z=pc==0
    for k,j in((1,3),(2,4),(3,5)):
        c=CM.copy(); has=(c[:,j]>0)&z; q=c[:,j].copy(); c[:,j]-=1; c[~has]=0
        Cs.append(fit(T,1,k,mM,c,ms,has)); r=r+np.where(has[:,None],q[:,None]*apply(T,Cs[-1],mM,c),0)
    return r,Cs
# baseline term from restricted-letter reasoning; colour tilt t
def term(x,o,g,h): return (x,1/x,o*x,o/x,g*x,h/x)
if __name__=='__main__':
    import time
    for nm,T in {'1':[term(1,.54,.53,.76)],
      '1+tilt':[term(1,.54,.53,.76),term(1.15,.54,.53,.76),term(1/1.15,.54,.53,.76)],
      '2':[term(1,.54,.53,.76),term(1,.4,.4,.7)],
      '2+tilt':[term(1,.54,.53,.76),term(1,.4,.4,.7),term(1.15,.54,.53,.76),term(1/1.15,.54,.53,.76)],
      '3+tilt':[term(1,.6,.6,.8),term(1,.35,.45,.7),term(1,.45,.35,.7),term(1.15,.54,.53,.76),term(1/1.15,.54,.53,.76)]}.items():
        t0=time.time(); b,_=Dside(T); a,_=Mside(T)
        print(nm,'both %.4f M %.4f D %.4f'%((tot(a,b)/ex).mean(),(tot(a,B)/ex).mean(),(tot(A,b)/ex).mean()),'%.0fs'%(time.time()-t0),flush=True)
