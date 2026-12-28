# one table for a set of kd types: g2.py basis_d "d list" out   (NOEX=1: colour-free constants) -> out.mu (factors per type and n), out.g8, prints value of these types
import sys,os
gd=int(sys.argv[1]); ds=[int(x) for x in sys.argv[2].split(',')]; out=sys.argv[3]; sys.argv=['x',os.environ.get('PF','out/P5w_5.bin'),'1',out]
K=int(os.environ['TOPK'])
top={tuple(map(int,l.split())) for l in open('/home/claude/r3/tracks/tableT6/ex/topn_2.txt').read().strip().split('\n')}
src=open('/home/claude/r3/tracks/tableT6/ex/basis_n.py').read().split("if GT<=2:")[0]; src=src.replace("if k[2] in done and float(x[7])>0:","if k[2] in done and float(x[7])>0 and k[2:] in top:"); exec(src)
types=[t for t in types if t[1] in ds]; g=(5,gd); M={}; tot=0; INF={}
for n in ns:
    B=[tab(*g,n)]; B=[np.where(b>0,b,1e-30) for b in B]; any_=np.max([tab(*t,n) for t in types],0)>0; B=[np.where(any_&(b<1),1.0,b) for b in B]
    q,mu=fit(B,n); f=np.ones(len(B[0]))
    for t in types: y=tab(*t,n); f=np.maximum(f,np.where(y>0,y/np.maximum(mu[t][0]*B[0],1e-300),0))
    INF[n]=(f,any_); M[n]=mu; tot+=sum((W[t+(n,)]*f*mu[t][0]*B[0]).sum() for t in types)
print('value of these types %.5e of exact tables %.5e'%(tot,sum((W[t+(n,)]*tab(*t,n)).sum() for t in types for n in ns)))
