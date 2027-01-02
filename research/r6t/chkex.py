# exact part of S2 and S1 (n >= 19, cap <= n-12): maxima of exg.bin / exm*.out against the frozen integers; S2 estimate
import numpy as np,pickle,collections
O='/home/claude/r3/r6final2/'; R='/home/claude/r3/tracks/r6/'; G=(0,2,5); w=[list(map(float,l.split())) for l in open('w2.txt')]
rd=lambda f:{tuple(map(int,l.split()[:3])):int(l.split()[3]) for l in open(f)}
C={};F={};M={}
for m in 'EI':
    C[m]={tuple(map(int,l.split()[:4])):int(l.split()[4]) for l in open(O+f'table_{m}.txt')}; F.update(rd(O+f'factors_{m}.txt')); M.update(rd(O+f'marks_{m}.txt'))
TO=[2,3,3,4,4,4];TG=[1,2,2,4,4,4];TH=[2,3,4,4,6,8]
v=np.arange(225); o,g,h=v//45,v//9%5,v%9
ok=[(o<=TO[t])&(g<=TG[t])&(h<=TH[t]) for t in range(6)]; WJ=.75**(o+g)*.875**h; worst=0; bad=0; cnt=0
with open('exg.bin','rb') as f:
    while True:
        k=np.fromfile(f,'i4',4)
        if len(k)<4: break
        T=np.fromfile(f,'f4',50625).reshape(225,225).astype(float)
        if k[0]<19: continue
        for d in range(6):
            wi=w[d][0]**(o+g)*w[d][1]**h; c=C['E' if d<3 else 'I'][tuple(k)]
            for gg in range(3):
                q=(T*ok[d][:,None]*ok[(0,2,5)[gg]][None,:]/wi[:,None]/WJ[None,:]).max()/(F[G[gg],d,int(k[0])]/2**20*c); worst=max(worst,q); bad+=q>1; cnt+=1
print('S1 exact part: tuples x types',cnt,'violations',bad,'largest ratio',worst)
worst=bad=cnt=0
for fn,q in (('exm2.out',40),('exm1.out',7.4)):
    for l in open(fn):
        x=l.split(); n,a,b,cap,gg,d=map(int,x[:6]); z=float(x[6])
        if n<19 or cap>n-12 or z==0: continue
        r=z/q/(M[G[gg],d,n]/2**20*C['E' if d<3 else 'I'][n,a,b,cap]); worst=max(worst,r); bad+=r>1; cnt+=1
print('S2 exact part',cnt,'violations',bad,'largest ratio',worst)
tot=0
for m,ds in (('E',(0,1,2)),('I',(3,4,5))):
    TT=float(open(R+f'kd_{m}.txt').readline().split()[1]); S=np.zeros((3,6,31)); c0={tuple(map(int,l.split()[1:5])):int(l.split()[5]) for l in open(f'm{m}none.tgt')}
    W=pickle.load(open(f'v{m}.W','rb')); cl=pickle.load(open(f'v{m}.cls','rb'))
    for u in range(64):
        a,r=divmod(u,8); a=min(a,7-a); r=min(r,7-r); e=0 if a+r==0 else (1 if min(a,r)==0 else 2); S[e]+=np.fromfile(R+f'out/{m}d41.{u}.bin').reshape(6,31)*4*TT
    for gg,e in enumerate(G):
        for d in ds:
            for n in range(27):
                ww=W[(e,d),n]; a0=sum(x*c0.get(k,0) for x,k in zip(ww,cl[n])); a1=sum(x*C[m].get(k,0) for x,k in zip(ww,cl[n])); tot+=M[e,d,n]/2**20*S[gg,d,n]*(a1/a0 if a0 else 1)
print('S2 estimate, distance 4 classes, %.4e'%tot)
