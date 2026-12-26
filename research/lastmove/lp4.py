import numpy as np, sys
from scipy.optimize import linprog
R=np.dtype([('i','<i4',9),('c','<f8',9)]); Tb=np.fromfile('wtab2.bin',dtype=R); NK=10
tab={(k,m):(lambda q:(q['i'][:,2:8],q['c']))(Tb[(Tb['i'][:,0]==k)&(Tb['i'][:,1]==m)]) for k in range(NK) for m in range(16)}
def load(fn):
    S=[];T=[]
    for l in open(fn):
        if l[0]=='T': T.append([len(S)]+l.split()[1:])
        else: S.append(l.split()[1:])
    return np.array(S,float),np.array(T,int)
S,TT=load(sys.argv[1] if len(sys.argv)>1 and sys.argv[1].endswith('.txt') else 'samp_C7.txt')
I=S[:,:11].astype(int); A=S[:,11:20]; B=S[:,20:29]; N=len(S); pM,pD,f,mM,mD=I[:,:5].T; CD=I[:,5:11]
ti,tk,tm,tc=TT[:,0],TT[:,1],TT[:,2],TT[:,3:9]
cap=40+f-(2+pM+pD+mM+mD)-pM-pD
def lim(e,po): return np.minimum(8-po,cap-e)
def tot(A,B):
    dA=np.diff(np.concatenate([np.zeros((N,1)),A],1),axis=1); t=np.zeros(N)
    for e in range(9):
        l=lim(e,pD); ok=(e<=8-pM)&(e<=cap)&(l>=0); t+=np.where(ok,dA[:,e]*B[np.arange(N),np.maximum(l,0)],0)
    return t
ex=tot(A,B)
def omega(O,pside,po):
    g=lambda e:np.where((e<=8-pside)&(e<=cap)&(lim(e,po)>=0),O[np.arange(N),np.maximum(lim(e,po),0)],0)
    return np.stack([g(e)-(g(e+1) if e<8 else 0) for e in range(9)],1)/ex[:,None]
def term(x,o,g,h): return (x,1/x,o*x,o/x,g*x,h/x)
def wprod(T,C): return np.exp(C@np.log(np.array(T)).T)
def lp(T,v,w,G,reg):
    out=np.zeros((9,len(T))); X=wprod(T,v)
    for E in range(9):
        ww=w[:,E]; sc=ww.max()
        if sc<=0: continue
        pos=ww>0; Rm=np.where(pos[:,None],X*sc/np.where(pos,ww,1)[:,None],X)
        if len(T)==1: out[E]=sc/Rm[pos].min(); continue
        ob=G[E]/max(G[E].max(),1e-300)+reg*Rm.mean(0)/Rm.mean(0).max()
        act=np.unique(np.concatenate([np.argsort(-ww)[:40],np.arange(0,len(v),max(1,len(v)//60))]))
        for it in range(80):
            r=linprog(ob,A_ub=-Rm[act],b_ub=-(pos[act]*1.),bounds=[(-1e3,1e3)]*len(T),method='highs')
            if r.status!=0: raise Exception(r.message)
            sl=Rm@r.x-pos; bad=np.argsort(sl)[:20]; bad=bad[sl[bad]<-1e-7]
            if len(bad)==0: break
            act=np.union1d(act,bad)
        out[E]=r.x*sc
    return out
def fit(T,k,m,cls,om):
    C=np.zeros((16,9,len(T)))
    for mm in range(16):
        v,w=tab[k,mm]
        if len(v)==0: continue
        sel=m==mm; G=np.einsum('nt,ne->et',wprod(T,cls[sel]),om[sel]) if sel.any() else np.zeros((9,len(T)))
        C[mm]=lp(T,v,w,G,1e-7 if sel.sum()>50 else 1e-3)
    return C
def apply(T,C,m,cls): return np.einsum('net,nt->ne',C[m],wprod(T,cls))
def Dside(T,O=None): C=fit(T,0,mD,CD,omega(A if O is None else O,pD,pM)); return apply(T,C,mD,CD),C
def Mside(T,O=None,kinds=range(NK),T1=None):
    om=omega(B if O is None else O,pM,pD); r=np.zeros((N,9)); Cs=[]
    for k in range(NK):
        TT_=T if k in kinds else T1; s=tk==k; C=fit(TT_,k,mM[ti[s]],tc[s],om[ti[s]]); Cs.append(C)
        np.add.at(r,ti[s],tm[s][:,None]*apply(TT_,C,mM[ti[s]],tc[s]))
    return r,Cs
bD=(1,.534,.529,.763); bM=(1,.548,.534,.751)
def var(base,s=1,x=1,g=1,h=None): return term(x,base[1]*s*g,base[2]*s/g,min(1.15,base[3]*(s**.6 if h is None else h)))
if __name__=='__main__':
    one=[term(*bM)]
    print('plain samples',N,'share of doubles in size: ',end='')
    rs=[]
    for lM,lD in (([(1,)],[(1,)]),([(1,),(.7,)],[(1,),(.7,)]),([(1,),(1,1/1.2)],[(1,),(.7,)]),([(1,),(1,1.2),(1,1/1.2)],[(1,),(.7,)]),([(1,),(.7,),(1,1.2),(1,1/1.2)],[(1,),(.7,),(1,1.2),(1,1/1.2)])):
        tM=[var(bM,*q) for q in lM];tD=[var(bD,*q) for q in lD]
        a,_=Mside(tM,None,range(4),one);b,_=Dside(tD); r=tot(a,b)/ex
        print(lM,lD,'both %.4f +- %.4f  M %.4f D %.4f'%(r.mean(),1.96*r.std()/N**.5,(tot(a,B)/ex).mean(),(tot(A,b)/ex).mean()),flush=True)
