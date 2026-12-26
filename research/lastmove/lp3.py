# as lp2, but the LP objective is the exact linear effect of each table entry on the mean of bound/size
import numpy as np
from scipy.optimize import linprog
import lp2
from lp2 import tab,tot,ex,wprod,apply,term,N,pM,pD,f,mM,mD,CD,CM,pc,A,B
cap=40+f-(2+pM+pD+mM+mD)-pM-pD
def omega(O,pside,pother): # weight of cum(E) for one side when the other side has cumulative table O
    w=np.zeros((N,9))
    g=lambda e:np.where((e<=8-pside)&(e<=cap)&(np.minimum(8-pother,cap-e)>=0),O[np.arange(N),np.maximum(np.minimum(8-pother,cap-e),0)],0)
    for e in range(9): w[:,e]=(g(e)-(g(e+1) if e<8 else 0))
    return w/ex[:,None]
def fit(T,ty,k,m,cls,om):
    C=np.zeros((16,9,len(T)))
    for mm in range(16):
        v,w=tab[ty,k,mm]
        if len(v)==0: continue
        sel=m==mm; X=wprod(T,v); G=np.einsum('nt,ne->et',wprod(T,cls[sel]),om[sel]) if sel.any() else np.zeros((9,len(T)))
        for E in range(9):
            ww=w[:,E]; sc=ww.max()
            if sc<=0: continue
            pos=ww>0; Rm=np.where(pos[:,None],X*sc/np.where(pos,ww,1)[:,None],X)
            ob=G[E]/max(G[E].max(),1e-300)+1e-7*Rm.mean(0)/Rm.mean(0).max()
            act=np.unique(np.concatenate([np.argsort(-ww)[:40],np.arange(0,len(v),max(1,len(v)//60))]))
            for it in range(80):
                r=linprog(ob,A_ub=-Rm[act],b_ub=-(pos[act]*1.),bounds=[(-1e3,1e3)]*len(T),method='highs')
                if r.status!=0: raise Exception(r.message)
                sl=Rm@r.x-pos; bad=np.argsort(sl)[:20]; bad=bad[sl[bad]<-1e-7]
                if len(bad)==0: break
                act=np.union1d(act,bad)
            C[mm,E]=r.x*sc
    return C
def Dside(T,Aref=A): C=fit(T,0,0,mD,CD,omega(Aref,pD,pM)); return apply(T,C,mD,CD),C
def Mside(T,Bref=B):
    om=omega(Bref,pM,pD); z=pc==0; Cs=[fit(T,1,0,mM,CM,om)]; r=apply(T,Cs[0],mM,CM)
    for k,j in((1,3),(2,4),(3,5)):
        c=CM.copy(); has=(c[:,j]>0)&z; q=c[:,j].copy(); c[:,j]-=1; c[~has]=0
        Cs.append(fit(T,1,k,mM,c,om*(q*has)[:,None])); r=r+np.where(has[:,None],q[:,None]*apply(T,Cs[-1],mM,c),0)
    return r,Cs
def loss(TM,TD):
    b,_=Dside(TD);a,_=Mside(TM); return (tot(a,b)/ex).mean(),(tot(a,B)/ex).mean(),(tot(A,b)/ex).mean()
def var(base,s=1,x=1,g=1,h=None): return term(x,base[1]*s*g,base[2]*s/g,min(1.15,base[3]*(s**.6 if h is None else h)))
bD=(1,.534,.529,.763); bM=(1,.548,.534,.751)
if __name__=='__main__':
    P=lambda b,l:[var(b,*q) for q in l]
    for l in ([(1,)],[(1,),(.7,)],[(1,),(.7,),(1,1.2),(1,1/1.2)],[(1,),(1.2,),(.7,)],[(1,),(1.25,),(.7,),(1,1.2),(1,1/1.2)],[(1,),(1.25,),(.7,),(1,1.2),(1,1/1.2),(1,1,1.3),(1,1,1/1.3),(1,1,1,.8),(1,1,1,1.2)],
      [(1,),(1.25,),(.7,),(1,1.2),(1,1/1.2),(1,1.5),(1,1/1.5),(1,1,1.3),(1,1,1/1.3),(1,1,1,.8),(1,1,1,1.2),(.7,1.2),(.7,1/1.2),(1.2,1.2),(1.2,1/1.2)]):
        print(len(l),l[1:],'both %.4f M %.4f D %.4f'%loss(P(bM,l),P(bD,l)),flush=True)
