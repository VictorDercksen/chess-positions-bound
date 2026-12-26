# tables (n terms) and proposal for mc2.cpp: dumptab2.py DK CAP nM nD w.. tags   (runs with MERGE=2)
import sys,numpy as np; from fit import *; import fit2
av=sys.argv[1:]; DK,CAP,nM,nD=int(av[0]),av[1],int(av[2]),int(av[3]); w=[tuple(map(float,x.split(','))) for x in av[4:4+nD+nM]]; wD,wM=w[:nD],w[nD:]; tg=av[4+nD+nM:]
c=Cells(CAP); P=[[load(tg[i*nD+j],c.N,range(64)) for j in range(nD)] for i in range(nM)]
v,CMs,CD=fit2.solve2(c,Tab('wtab2.bin',DK==1),Tab('wtab2.bin',False),wM,wD,P,3,False)
val=sum((omega(c.cap,CD[:,:,j],c.a,c.b,c.d)*CMs[g][c.m][:,:,i]).sum(1)*P[i][j][s].reshape(-1)*c.v for i in range(nM) for j in range(nD) for g,s in ((0,0),(1,4)))
H=np.zeros((9,9,16,16));np.add.at(H,(c.a,c.b,c.m,c.d),4*val); H=np.maximum(H,0)
with open('mctab2.txt','w') as f:
    print(CAP[0],DK,nD,nM,v,file=f)
    for x in wD+wM: print(*x,file=f)
    for C in (CD,CMs[0],CMs[1]):
        for t in range(C.shape[2]): print(*['%.17g'%x for x in C[:,:,t].ravel()],file=f)
    print(*H.ravel(),file=f)
