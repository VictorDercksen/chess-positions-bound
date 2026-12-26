# castling and en passant parts with one weight term. special.py DK CAP oD,gD,hD oM,gM,hM CASTAG EPTAG CASEPTAG   (tag '-' = skip)
import sys
from fit import *
def onebound(c,TM,TD,wM,wD,S):
    one=np.ones((16,9,1)); CD=solve(TD,[wD],0,one,True); t=0
    for st in range(11):
        if not S[st].any(): continue
        CM=solve(TM,[wM],KIND[st],one); o=omega(c.cap,CD[:,:,0],c.a,c.b,c.d); t+=((S[st].reshape(-1)*c.v)[:,None]*o*CM[c.m][:,:,0]).sum()
    return t
if __name__=='__main__':
    DK=int(sys.argv[1]);CAP=sys.argv[2];wD,wM=[tuple(map(float,x.split(','))) for x in sys.argv[3:5]];cas,ep,ce=sys.argv[5:8]
    fn=['wtab2.bin','wtab2_r1.bin','wtab2_r2.bin']; c=Cells(CAP); TM=[Tab(f,DK==1) for f in fn]; TD=[Tab(f,False) for f in fn]; tot=0
    for tag,nm in ((cas,'castling right, no en passant'),(ce,'castling right and en passant')):
        if tag=='-': continue
        t=sum(2*onebound(c,TM[bin(u>>2).count('1')],TD[bin(u&3).count('1')],wM,wD,load(tag,c.N,[u])) for u in range(1,16)); print(nm,'%.4e'%t); tot+=t
    if ep!='-': t=4*onebound(c,TM[0],TD[0],wM,wD,load(ep,c.N,range(64))); print('en passant, no castling right %.4e'%t); tot+=t
    print('sum %.4e'%tot)
