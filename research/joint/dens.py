# mass of the one-term K+L1 bound by final pawn state (cap 5), for the choice of lumps
import numpy as np
from fit import *
c=Cells(5);wD=[(.5352,.5254,.7542)];wM=[(.5026,.5022,.7634)]
P=[[load('L_11',c.N,range(64))]];pr=Problem(c,Tab('wtab2.bin',True),Tab('wtab2.bin',False),wM,wD,P);pr.run(1,False)
val=sum((omega(c.cap,pr.CD[:,:,0],c.a,c.b,c.d)*pr.CMs[k][c.m][:,:,0]).sum(1)*sum(pr.P[0][0][q] for q in K4[k]) for k in range(4))
q=np.loadtxt('out/p8_5.txt',dtype=int); off=np.cumsum(np.r_[0,(q[:,4]+1)*16]); np.savetxt('val8_5.txt',[max(val[off[i]:off[i+1]].sum(),0) for i in range(len(q))])
