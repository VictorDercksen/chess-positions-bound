import numpy as np,fit
T=fit.Tab('wtab2.bin',True);TD=fit.Tab('wtab2.bin',False);w=[(17/32,17/32,.75)];one=np.ones((16,9,1))
C=[fit.solve(T,w,k,one)[:,:,0] for k in range(4)]
for nm,k in (('P',0),('RQ',1),('BQ',2),('N',3)):
    q=np.where(C[1]>0,C[k]/np.where(C[1]>0,C[1],1),0); print(nm); 
    for m in range(8,15): print('  m',m,q[m].round(3))
