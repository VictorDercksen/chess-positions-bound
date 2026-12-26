exec(open('scanr.py').read().split("for r in")[0])
# generic grouping: groups of kinds with factors; each group one table
def bound(groups):
    A=[[P[i][0].reshape(11,-1)*c.v for i in range(2)]]; A=A[0]; one=np.ones((16,9,1)); CD=np.zeros((16,9,1)); CD[:]=solve(TD,wD,0,one,True)
    for it in range(2):
        G2=np.zeros((16,9,1)); 
        for g in groups:
            class TT: r={}
            for mm in range(16):
                TT.r[0,mm]=(np.concatenate([T.r[k,mm][0] for k in g]),np.concatenate([T.r[k,mm][1]/rr for k,rr in g.items()]))
            pol=[sum(sum(A[i][q] for q in K4[k])*rr for k,rr in g.items()) for i in range(2)]
            G=np.zeros((16,9,2)); o=omega(c.cap,CD[:,:,0],c.a,c.b,c.d)
            for i in range(2): np.add.at(G[:,:,i],c.m,o*pol[i][:,None])
            C=solve(TT,wM,0,G)
            for i in range(2): np.add.at(G2[:,:,0],c.d,omega(c.cap,C[:,:,i],c.b,c.a,c.m)*pol[i][:,None])
        CD=solve(TD,wD,0,G2,True)
    return 4*(G2*CD).sum()
for n,g in (('separate',[{0:1},{1:1},{2:1},{3:1}]),('0|RQ+BQ|N',[{0:1},{1:1,2:1},{3:1}]),('0|all .56',[{0:1},{1:1,2:1,3:.56}]),('0|all .53',[{0:1},{1:1,2:1,3:.53}]),('0+N .28|RQ+BQ',[{0:1,3:.28},{1:1,2:1}]),('0+RQ+BQ|N',[{0:1,1:.5,2:.5},{3:1}]),('all .5 .28',[{0:1,1:.5,2:.5,3:.28}]),('all .49 .275',[{0:1,1:.49,2:.49,3:.275}]),('all .49 .5',[{0:1,1:.49,2:.5,3:.28}])): print(n,'%.4e'%bound(g),flush=True)
