# runs with MERGE=2: status 0 = none, pawn, R/Q (factor 1/2), B/Q (factor 1/2); status 4 = knight checker. Two tables for M.
# fit2.py DK CAP nM nD wD.. wM.. tags (row = M, column = D)
import sys
from fit import *
GROUPS=[({0:1.,1:.5,2:.5},0),({3:1.},4)]
def prep(T):
    r=[]
    for g,_ in GROUPS:
        class TT: pass
        TT.r={(0,mm):(np.concatenate([T.r[k,mm][0] for k in g]),np.concatenate([T.r[k,mm][1]/x for k,x in g.items()])) for mm in range(16)}; r.append(TT)
    return r
def solve2(c,T,TD,wM,wD,P,its=3,log=True):
    nM,nD=len(wM),len(wD); TT=prep(T); Q=[[[p[s].reshape(-1)*c.v for _,s in GROUPS] for p in q] for q in P]; one=np.ones((16,9,1)); CD=np.zeros((16,9,nD)); CD[:,:,:1]=solve(TD,wD[:1],0,one,True)
    for it in range(its):
        CMs=[]
        for g in range(2):
            G=np.zeros((16,9,nM))
            for i in range(nM): np.add.at(G[:,:,i],c.m,sum(omega(c.cap,CD[:,:,j],c.a,c.b,c.d)*Q[i][j][g][:,None] for j in range(nD)))
            CMs.append(solve(TT[g],wM,0,G))
        G=np.zeros((16,9,nD))
        for j in range(nD): np.add.at(G[:,:,j],c.d,sum(omega(c.cap,CMs[g][:,:,i],c.b,c.a,c.m)*Q[i][j][g][:,None] for i in range(nM) for g in range(2)))
        CD=solve(TD,wD,0,G,True); v=4*(G*CD).sum()
        if log: print('  iteration',it,'%.5e'%v,flush=True)
    return v,CMs,CD
if __name__=='__main__':
    av=sys.argv[1:]; DK,CAP,nM,nD=int(av[0]),av[1],int(av[2]),int(av[3]); w=[tuple(map(float,x.split(','))) for x in av[4:4+nD+nM]]; wD,wM=w[:nD],w[nD:]; tg=av[4+nD+nM:]
    c=Cells(CAP); P=[[load(tg[i*nD+j],c.N,range(64)) for j in range(nD)] for i in range(nM)]
    v,_,_=solve2(c,Tab('wtab2.bin',DK==1),Tab('wtab2.bin',False),wM,wD,P); print('two statuses, at most one checker, plain, %dx%d terms: %.5e'%(nM,nD,v))
