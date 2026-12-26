from fit2 import *; import numpy as np
w=(17/32,17/32,.75); c=Cells('5L.0005'); T=Tab('wtab2.bin',True);TD=Tab('wtab2.bin',False)
print('lumps 5e-4, separate statuses %.5e'%(4*Problem(c,T,TD,[w],[w],[[load('V5',c.N,range(64))]]).run(2,False)))
print('lumps 5e-4, two statuses      %.5e'%solve2(c,T,TD,[w],[w],[[load('V2',c.N,range(64))]],2,False)[0])
import fit2; fit2.GROUPS[:]=[({0:1.,1:.5,2:.5,3:18/64},0)]
def one():
    TT=fit2.prep(T)[0]; p=load('V1',c.N,range(64))[0].reshape(-1)*c.v; CD=solve(TD,[w],0,np.ones((16,9,1)),True); o=np.ones((16,9,1)); CM=solve(TT,[w],0,o); return 4*((omega(c.cap,CD[:,:,0],c.a,c.b,c.d)*CM[c.m][:,:,0]).sum(1)*p).sum()
print('lumps 5e-4, one status        %.5e'%one())
