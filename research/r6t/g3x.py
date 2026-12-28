# one table for a set of kd types: g2.py basis_d "d list" out   (NOEX=1: colour-free constants) -> out.mu (factors per type and n), out.g8, prints value of these types
import sys,os
gd=int(sys.argv[1]); ds=[int(x) for x in sys.argv[2].split(',')]; out=sys.argv[3]; os.environ['NOEX']='1'
sys.argv=['x',os.environ.get('PF','out/P5w_5.bin'),'1',out]
exec(open('basis.py').read().split("if GT<=2:")[0])
types=[t for t in types if t[1] in ds]; g=(5,gd); M={}; tot=0; INF={}
for n in ns:
    B=[tab(*g,n)]; B=[np.where(b>0,b,1e-30) for b in B]; any_=np.max([tab(*t,n) for t in types],0)>0; B=[np.where(any_&(b<1),1.0,b) for b in B]
    q,mu=fit(B,n); f=np.ones(len(B[0]))
    for t in types: y=tab(*t,n); f=np.maximum(f,np.where(y>0,y/np.maximum(mu[t][0]*B[0],1e-300),0))
    INF[n]=(f,any_); M[n]=mu; tot+=sum((W[t+(n,)]*f*mu[t][0]*B[0]).sum() for t in types)
print('value of these types %.5e of exact tables %.5e'%(tot,sum((W[t+(n,)]*tab(*t,n)).sum() for t in types for n in ns)))

import math
Q=1<<20; mach='E' if 0 in ds else 'I'; tag=out
with open(tag+'.tgt','w') as f:
    for n in ns:
        fi,any_=INF[n]; b=tab(*g,n)
        for i,k in enumerate(cls[n]):
            if n<=26 and any_[i]: f.write('%d %d %d %d %d %d\n'%((0 if mach=='E' else 1,)+k+(math.ceil(max(b[i],1)*fi[i]*(1+1e-9)),)))
with open(tag+'.fac','w') as f:
    for gi,e in enumerate((0,2,5)):
        for d in ds:
            for n in range(27): x=M[n][(e,d)][0] if n in M else 0; f.write('%d %d %d %d %d\n'%(0 if mach=='E' else 1,gi,d,n,math.ceil(x*(1+1e-6)*Q)+1 if x>0 else 0))
pickle.dump({(t,n):W[t+(n,)] for t in types for n in ns},open(tag+'.W','wb')); pickle.dump({n:cls[n] for n in ns},open(tag+'.cls','wb'))
