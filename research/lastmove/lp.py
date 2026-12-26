import numpy as np, itertools, sys
from scipy.optimize import linprog
W=np.fromfile('wstar.bin').reshape(4,16,5,5,9,9)
S=np.loadtxt('samp_L1.txt'); I=S[:,:12].astype(int); A=S[:,13:22]; B=S[:,22:31]; N=len(S)
pM,pD,f,mM,mD,o,g,h,o2,g2,h2,pc=I.T
def tot(A,B):
    dA=np.diff(np.concatenate([np.zeros((N,1)),A],1),axis=1); cap=40+f-(2+pM+pD+mM+mD)-pM-pD
    t=np.zeros(N)
    for e in range(9):
        lim=np.minimum(8-pD,cap-e); ok=(e<=8-pM)&(e<=cap)&(lim>=0)
        t+=np.where(ok,dA[:,e]*B[np.arange(N),np.maximum(lim,0)],0)
    return t
ex=tot(A,B)
def Mside(F): # F(k,m,o,g,h)->N x9
    r=F(0,mM,o2,g2,h2).copy(); z=(pc==0)[:,None]
    r+=z*o2[:,None]*np.where((o2>0)[:,None],F(1,mM,np.maximum(o2-1,0),g2,h2),0)
    r+=z*g2[:,None]*np.where((g2>0)[:,None],F(2,mM,o2,np.maximum(g2-1,0),h2),0)
    r+=z*h2[:,None]*np.where((h2>0)[:,None],F(3,mM,o2,g2,np.maximum(h2-1,0)),0)
    return r
Fs=lambda k,m,o,g,h:W[k,m,o,g,h]
if __name__=='__main__':
    AS=Mside(Fs);BS=Fs(0,mD,o,g,h)
    print('loss of colour split only: both',(tot(AS,BS)/ex).mean(),'M',(tot(AS,B)/ex).mean(),'D',(tot(A,BS)/ex).mean())
    def fit(terms,k,m,oo,gg,hh):
        # returns c[m][E][t]
        C=np.zeros((16,9,len(terms)));
        for mm in range(16):
            v=[(a,b,c) for a in range(5) for b in range(5) for c in range(9) if W[k,mm,a,b,c,8]>0]
            if not v: continue
            sel=(m==mm); cnt={}
            for x in zip(oo[sel],gg[sel],hh[sel]): cnt[x]=cnt.get(x,0)+1
            X=np.array([[t[0]**a*t[1]**b*t[2]**c for t in terms] for a,b,c in v])
            wt=np.array([cnt.get(x,0)+1e-3 for x in v])
            for E in range(9):
                w=np.array([W[k,mm][x][E] for x in v]); pos=w>0
                # minimise sum wt * (X c)/w  st X c>=w ; scale rows by 1/w (rows with w=0 : X c>=0)
                R=np.where(pos[:,None],X/np.where(pos,w,1)[:,None],X); rhs=pos*1.
                sc=w.max(); r=linprog((wt[pos,None]*R[pos]*sc).sum(0),A_ub=-R*sc,b_ub=-rhs*(1) ,bounds=[(None,None)]*len(terms),method='highs')
                if r.status!=0: print('lp',k,mm,E,r.message); continue
                C[mm,E]=r.x*sc
        return C
    def FF(terms,Cs):
        T=np.array(terms)
        def F(k,m,o,g,h):
            w=T[None,:,0]**o[:,None]*T[None,:,1]**g[:,None]*T[None,:,2]**h[:,None]
            return np.einsum('net,nt->ne',Cs[k][m],w)
        return F
    for terms in ([(.54,.53,.76)],[(.54,.53,.76),(.4,.4,.7)],[(.6,.6,.8),(.45,.45,.7)],[(.7,.7,.85),(.4,.4,.65)],[(.7,.7,.8),(.5,.5,.75),(.3,.3,.7)]):
        cD=[fit(terms,0,mD,o,g,h)]
        z=pc==0
        cM=[fit(terms,0,mM,o2,g2,h2),fit(terms,1,mM,np.maximum(o2-1,0),g2,h2),fit(terms,2,mM,o2,np.maximum(g2-1,0),h2),fit(terms,3,mM,o2,g2,np.maximum(h2-1,0))]
        AT=Mside(FF(terms,cM));BT=FF(terms,cD)(0,mD,o,g,h)
        print(terms,'both %.4f M %.4f D %.4f'%((tot(AT,BT)/ex).mean(),(tot(AT,B)/ex).mean(),(tot(A,BT)/ex).mean()),flush=True)
