import sys,numpy as np
from collections import defaultdict
av=sys.argv[:]; sys.argv=['pred.py','samp_01.txt','1','1','1','.5333,.5269,.7657','.5419,.5301,.7615']
exec(open('pred2.py').read().replace("(np.loadtxt('k5.txt')>0)",'True').replace('av=sys.argv[:];','av=sys.argv[:];'))
import fit
c=fit.Cells(0);TM=fit.Tab('wtab2.bin',True);TD=fit.Tab('wtab2.bin',False);wD=(.5333,.5269,.7657);wM=(.5419,.5301,.7615)
P=[[fit.load('Z0',c.N,range(64))]]; pr=fit.Problem(c,TM,TD,[wM],[wD],P); pr.run(1,False)
val=np.zeros(c.N*16)
for k in range(4): val+=(fit.omega(c.cap,pr.CD[:,:,0],c.a,c.b,c.d)*pr.CMs[k][c.m][:,:,0]).sum(1)*sum(pr.P[0][0][q] for q in fit.K4[k])
val*=4
e=ww*r/len(w)*T
fens=[l.split() for l in open('s01.fen')]; fens=[x for x in fens if x[2]=='-' and x[3]=='-']; wt=np.array([x[1]=='w' for x in fens])
print('sample by side to move w/b %.4e %.4e  loss-free %.4e %.4e'%(e[wt].sum(),e[~wt].sum(),(ww*wt).sum()/len(w)*T,(ww*~wt).sum()/len(w)*T),'DP half %.4e'%(val.sum()/2))
def cmp(nm,ks,kc):
    print(nm); 
    for q in np.unique(kc):
        s=val[kc==q].sum(); m=ks==q; x=e[m].sum(); er=np.sqrt((e[m]**2).sum())
        if s>2e42: print('  %3d  DP %.3e  sample %.3e +- %.1e  ratio %.3f'%(q,s,x,er,s/max(x,1)))
pM_,pD_,f_,mM_,mD_=pM,pD,f,mM,mD
cmp('pawns',pM_+pD_,c.a+c.b); cmp('officers',mM_+mD_,c.m+c.d); cmp('men',pM_+pD_+mM_+mD_+2,c.a+c.b+c.m+c.d+2); cmp('f',f_,c.f); cmp('mM',mM_,c.m); cmp('mD',mD_,c.d)
