import numpy as np
from fit import *
c=Cells(5);wD=[(.5352,.5254,.7542),(.4132,.4421,.7399)];wM=[(.5026,.5022,.7634),(.4402,.4596,.7907)]
P=[[load('L_%d%d'%(i,j),c.N,range(64)) for j in (1,2)] for i in (1,2)];pr=Problem(c,Tab('wtab2.bin',True),Tab('wtab2.bin',False),wM,wD,P);pr.run(3,False)
t=[];
for i in range(2):
    for j in range(2):
        x=[4*((omega(c.cap,pr.CD[:,:,j],c.a,c.b,c.d)*pr.CMs[k][c.m][:,:,i]).sum(1)*sum(pr.P[i][j][q] for q in K4[k])) for k in range(4)]; t.append(sum(x)); print(i+1,j+1,'%.4e'%sum(y.sum() for y in x))
print('sum %.6e, sum of absolute values of the terms by cell %.3e'%(sum(t).sum(),sum(np.abs(x) for x in t).sum()))
