# two weight terms per side for the statuses with at most one checker; double checks keep one term.
# usage: final2.py TAG11 TAG12 TAG21 TAG22 DK1?   (TAGij: term i of M, term j of D)
import sys; av=sys.argv[:]; sys.argv=['x']
exec(open('final.py').read().split("if __name__")[0])
from scipy.optimize import linprog
tags=av[1:5]; ring=av[5]=='1'
WD=[(.5333,.5269,.7657),(.4004,.4161,.6868)]; WM=[(.5419,.5301,.7615),(.35,.404,.70)]
P=[[polys(tags[2*i+j])[0] for j in range(2)] for i in range(2)]
Tb=np.fromfile('wtab2.bin',dtype=R); a,b,f,m,d,v=cells.T; v=v>0; nc=len(a); ar=np.arange(nc); cap=40+f-(2+a+b+m+d)-a-b
K4=[[0,1],[2],[3],[4]] # statuses per kind 0..3
def rowsof(k,mm):
    q=Tb[(Tb['i'][:,0]==k)&(Tb['i'][:,1]==mm)]
    if ring and k<4: q=q[q['i'][:,4]==0]
    return q['i'],q['c']
def X(ws,i): return np.stack([w[0]**(i[:,4]+i[:,5])*w[1]**i[:,6]*w[2]**i[:,7] for w in ws],1)
def mono(ws,C): # number of class vectors and E where the D bound decreases in E, and worst relative drop
    n=0;w=0.
    for mm in range(16):
        i,c=rowsof(0,mm)
        if len(i)==0: continue
        y=X(ws,i)@C[mm].T; dr=(y[:,:-1]-y[:,1:])/np.maximum(np.abs(y[:,1:]),1e-300); n+=(dr>1e-9).sum(); w=max(w,dr.max())
    return n,w
def solve(ws,k,G,inc=False): # inc: also require the bound to be nondecreasing in E (needed for D: summation by parts)
    # G[m][E][t] objective -> C[m,E,t], every row of the class table is a constraint
    C=np.zeros((16,9,2))
    for mm in range(16):
        i,c=rowsof(k,mm)
        if len(i)==0: continue
        x=X(ws,i)
        for E in range(9):
            w=c[:,E]; sc=w.max()
            if sc<=0: continue
            pos=w>0; Rm=np.where(pos[:,None],x*sc/np.where(pos,w,1)[:,None],x); ob=G[mm,E]
            low=w/sc
            if inc and E: low=np.maximum(low,(x@C[mm,E-1])/sc)
            Rm=x/np.maximum(low,1e-12)[:,None]; one=(low>0)*1.
            if ob.max()<=0: C[mm,E]=[sc/Rm[low>0][:,0].min(),0]; continue
            r=linprog(ob/ob.max(),A_ub=-Rm,b_ub=-one,bounds=[(-1e3,1e3)]*2,method='highs'); assert r.status==0,r.message
            y=r.x+[1e-6,0]; assert (x@y-low).min()>=-1e-12 and (x@y*sc-w).min()>=-1e-9*sc; C[mm,E]=y*sc
    return C
def omega(O,ps,po,mo): # weight of cum(e) of one side given cumulative table O of the other
    g=lambda e:np.where((e<=8-ps)&(np.minimum(8-po,cap-e)>=0),O[mo,np.maximum(np.minimum(8-po,cap-e),0)],0)
    return np.stack([g(e)-(g(e+1) if e<8 else 0) for e in range(9)],1)
def objM(CD,k):
    G=np.zeros((16,9,2))
    for i in range(2):
        t=sum(omega(CD[:,:,j],a,b,d)*(sum(P[i][j][s] for s in K4[k])*v)[:,None] for j in range(2)); np.add.at(G[:,:,i],m,t)
    return G
def objD(CMs):
    G=np.zeros((16,9,2))
    for j in range(2):
        t=sum(omega(CMs[k][:,:,i],b,a,m)*(sum(P[i][j][s] for s in K4[k])*v)[:,None] for k in range(4) for i in range(2)); np.add.at(G[:,:,j],d,t)
    return G
CD=np.stack([table1(Tb,0,WD[0],False),np.zeros((16,9))],2)
for it in range(2):
    CMs=[solve(WM,k,objM(CD,k)) for k in range(4)]; G=objD(CMs); CD0=solve(WD,0,G); CD=solve(WD,0,G,True); print('without/with monotone constraint: violations',mono(WD,CD0),mono(WD,CD),'value without %.5e'%(4*(G*CD0).sum())); print('iteration',it,'at most one checker, plain: %.5e'%(4*(G*CD).sum()),flush=True)
one=4*(G*CD).sum(); x=4*bound(tags[0],WD[0],WM[0],ring)
print('one term %.5e  two terms %.5e  doubles (one term) %.5e  plain total %.5e'%(x[:5].sum(),one,x[5:].sum(),one+x[5:].sum()))
