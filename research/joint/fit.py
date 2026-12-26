# usage: fit.py DK CAP DBLTAG|- nM nD  oD,gD,hD ...(nD)  oM,gM,hM ...(nM)  TAG_11 TAG_12 .. (row = term of M, column = term of D)
# Rigorous form: letters of a side with class vector v and excess <= E are at most sum_t C[m,E,t] X_t(v), checked for all class vectors;
# the bound of D is nondecreasing in E (needed for summation by parts). Result = 2 (colour) * 2 (mirror) * sum.
import sys,numpy as np,os
from scipy.optimize import linprog
R=np.dtype([('i','<i4',9),('c','<f8',9)]); KIND=[0,0,1,2,3,4,5,6,7,8,9]; K4=[[0,1],[2],[3],[4]]
def load(tag,N,units): return sum(np.fromfile('out/%s.%d.bin'%(tag,u)).reshape(11,N,16) for u in units)
class Cells:
    def __init__(s,CAP):
        q=np.loadtxt('out/p8_%s.txt'%CAP,dtype=int); rows=[(a,b,f,T,m) for a,b,f,T,mm in q for m in range(mm+1)]; r=np.array(rows); s.N=len(r)
        a,b,f,T,m=[np.repeat(r[:,i],16) for i in range(5)]; d=np.tile(np.arange(16),s.N)
        ea=np.maximum(m-7,0);eb=np.maximum(d-7,0); s.v=(a+ea<=8)&(b+eb<=8)&(2+2*a+2*b+m+d+ea+eb<=40+f)&(m+d<=T)
        s.a,s.b,s.f,s.m,s.d=a,b,f,m,d; s.cap=40+f-(2+a+b+m+d)-a-b
def omega(cap,O,ps,po,mo):
    g=lambda e:np.where((e<=8-ps)&(np.minimum(8-po,cap-e)>=0),O[mo,np.maximum(np.minimum(8-po,cap-e),0)],0)
    return np.stack([g(e)-(g(e+1) if e<8 else 0) for e in range(9)],1)
class Tab:
    def __init__(s,fn,ring):
        q=np.fromfile(fn,dtype=R); s.r={}
        for k in range(10):
            for mm in range(16):
                x=q[(q['i'][:,0]==k)&(q['i'][:,1]==mm)]
                if ring and k<4: x=x[x['i'][:,4]==0]
                s.r[k,mm]=(x['i'],x['c'])
def X(ws,i): return np.stack([w[0]**(i[:,4]+i[:,5])*w[1]**i[:,6]*w[2]**i[:,7] for w in ws],1)
def solve(T,ws,k,G,inc=False):
    n=len(ws); C=np.zeros((16,9,n))
    for mm in range(16):
        i,c=T.r[k,mm]
        if len(i)==0: continue
        x=X(ws,i)
        for E in range(9):
            w=c[:,E]; sc=w.max()
            if sc<=0: continue
            low=w/sc
            if inc and E: low=np.maximum(low,(x@C[mm,E-1])/sc)
            pos=low>0; ob=G[mm,E]
            if n==1 or ob.max()<=0: C[mm,E,0]=(low[pos]/x[pos,0]).max()*sc*(1+1e-9); continue
            Rm=x/np.maximum(low,1e-12)[:,None]; ob=ob/ob.max(); act=np.unique(np.r_[np.argsort(-low)[:60],np.arange(0,len(low),max(1,len(low)//80))])
            for it in range(200):
                r=linprog(ob,A_ub=-Rm[act],b_ub=-(pos[act]*1.),bounds=[(-1e3,1e3)]*n,method='highs'); assert r.status==0,r.message
                sl=Rm@r.x-pos; bad=np.argsort(sl)[:30]; bad=bad[sl[bad]<-1e-7]
                if len(bad)==0: break
                act=np.union1d(act,bad)
            y=r.x+np.r_[2e-6,np.zeros(n-1)]
            while (x@y-low).min()<0: y=y*(1+1e-6)+np.r_[1e-6,np.zeros(n-1)]
            C[mm,E]=y*sc
    return C
class Problem:
    def __init__(s,cells,TM,TD,wM,wD,P): # P[i][j]: array 11 x cells
        s.c,s.TM,s.TD,s.wM,s.wD=cells,TM,TD,wM,wD; s.P=[[(p.reshape(11,-1)*cells.v) for p in q] for q in P]
    def objM(s,CD,k):
        c=s.c; G=np.zeros((16,9,len(s.wM)))
        for i in range(len(s.wM)):
            t=sum(omega(c.cap,CD[:,:,j],c.a,c.b,c.d)*sum(s.P[i][j][q] for q in K4[k])[:,None] for j in range(len(s.wD))); np.add.at(G[:,:,i],c.m,t)
        return G
    def objD(s,CMs):
        c=s.c; G=np.zeros((16,9,len(s.wD)))
        for j in range(len(s.wD)):
            t=sum(omega(c.cap,CMs[k][:,:,i],c.b,c.a,c.m)*sum(s.P[i][j][q] for q in K4[k])[:,None] for k in range(4) for i in range(len(s.wM))); np.add.at(G[:,:,j],c.d,t)
        return G
    def run(s,its=3,verbose=True):
        z=np.zeros((16,9,1)); one=np.ones((16,9,1)); CD=np.zeros((16,9,len(s.wD))); CD[:,:,:1]=solve(s.TD,s.wD[:1],0,one,True)
        best=1e99
        for it in range(its):
            CMs=[solve(s.TM,s.wM,k,s.objM(CD,k)) for k in range(4)]; G=s.objD(CMs); CD=solve(s.TD,s.wD,0,G,True); v=(G*CD).sum(); best=min(best,v)
            if verbose: print('  iteration',it,'%.5e'%v,flush=True)
        s.CMs,s.CD=CMs,CD; return v
def doubles(cells,TM,TD,wM1,wD1,S): # one weight term, kinds 4..9
    one=np.ones((16,9,1)); CD=solve(TD,[wD1],0,one,True); r=[]
    for st in range(11): # the run contains double checks only; a pawn and an officer are stored as SO, SG
        CM=solve(TM,[wM1],KIND[st],one); o=omega(cells.cap,CD[:,:,0],cells.a,cells.b,cells.d); r.append(((S[st].reshape(-1)*cells.v)[:,None]*o*CM[cells.m][:,:,0]).sum())
    return np.array(r)
if __name__=='__main__':
    av=sys.argv[1:]; DK=int(av[0]);CAP=av[1];dt=av[2];nM,nD=int(av[3]),int(av[4]); w=[tuple(map(float,x.split(','))) for x in av[5:5+nD+nM]]; wD,wM=w[:nD],w[nD:]; tg=av[5+nD+nM:]
    c=Cells(CAP); T=Tab('wtab2.bin',DK==1); TD=Tab('wtab2.bin',False); P=[[load(tg[i*nD+j],c.N,range(64)) for j in range(nD)] for i in range(nM)]
    pr=Problem(c,T,TD,wM,wD,P); v=4*pr.run(); print('at most one checker, plain, %dx%d terms: %.5e'%(nM,nD,v))
    if dt!='-': x=4*doubles(c,T,TD,wM[0],wD[0],load(dt,c.N,range(64))); print('double checks %.5e'%x.sum(),x)
