# writes the one-term tables and the proposal distribution for mc.cpp: dumptab.py TAG CAP wD wM
import sys,numpy as np,fit
tag,CAP=sys.argv[1],int(sys.argv[2]);wD,wM=[tuple(map(float,x.split(','))) for x in sys.argv[3:5]]
c=fit.Cells(CAP);TM=fit.Tab('wtab2.bin',True);TD=fit.Tab('wtab2.bin',False);P=[[fit.load(tag,c.N,range(64))]];pr=fit.Problem(c,TM,TD,[wM],[wD],P);v=4*pr.run(1,False)
val=np.zeros(c.N*16)
for k in range(4): val+=4*(fit.omega(c.cap,pr.CD[:,:,0],c.a,c.b,c.d)*pr.CMs[k][c.m][:,:,0]).sum(1)*sum(pr.P[0][0][q] for q in fit.K4[k])
H=np.zeros((9,9,16,16));np.add.at(H,(c.a,c.b,c.m,c.d),val)
with open('mctab.txt','w') as f:
    print(CAP,*wD,*wM,v,file=f)
    for C in [pr.CD]+pr.CMs: print(*C[:,:,0].ravel(),file=f)
    print(*H.ravel(),file=f)
