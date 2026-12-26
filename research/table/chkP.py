# independent enumeration of the weighted shape sum for one king square, few men, against the modular DP without lumps (exact)
import numpy as np,itertools,sys
from fractions import Fraction as Fr
from collections import defaultdict
PR=[281474976710597,281474976710591,281474976710567,281474976710563,281474976710509,281474976710491,281474976710467,281474976710423]
M=1
for p in PR: M*=p
co=[M//p*pow(M//p,-1,p) for p in PR]; SH=131
q=np.loadtxt('out/p8x_5.txt',dtype=int); off=np.cumsum(np.r_[0,q[:,4]+1]); R=off[-1]
LD=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]; ND=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
w=dict(l=Fr(3,4),k=Fr(7,8),a=Fr(29,32),h=Fr(61,64),p=Fr(7,8))
for km in (27,8):
    x=np.fromfile('out/NL.%d.bin'%km).reshape(11,R,16)[0,:,:8].astype(np.int64)%np.array(PR); H=defaultdict(int)
    for i,(a,b,f,T,mm) in enumerate(q.tolist()):
        for n in range(mm+1):
            if n<=3 and a+b<=2: H[n,a,b,f]+=sum(int(r)*k for r,k in zip(x[off[i]+n],co))*pow(2,SH,M)%M
    B=defaultdict(int); K=(km//8,km%8)
    ray=[[(K[0]+j*d[0],K[1]+j*d[1]) for j in range(1,8) if 0<=K[0]+j*d[0]<8 and 0<=K[1]+j*d[1]<8] for d in LD]; kn={(K[0]+d[0],K[1]+d[1]) for d in ND}
    # full enumeration, n<=2, a+b<=2 (n<=1 for two pawns)
    G=defaultdict(int); L4=2**20
    for kd in range(32):
        D=(kd//8,kd%8)
        if max(abs(K[0]-D[0]),abs(K[1]-D[1]))<2: continue
        adj={(D[0]+d[0],D[1]+d[1]) for d in LD}; kh={(D[0]+d[0],D[1]+d[1]) for d in ND}; fr=[(f,r) for f in range(8) for r in range(8) if (f,r)!=K and (f,r)!=D]; pw=[s for s in fr if 0<s[1]<7]
        kdw={s:(w['a'] if s in adj else w['h'] if s in kh else Fr(1))*(w['k'] if s in kn else 1) for s in fr}
        for a,b,nm in ((0,0,2),(1,0,2),(0,1,2),(1,1,1),(2,0,1),(0,2,1)):
            for P in itertools.combinations(pw,a):
                for Q in itertools.combinations([s for s in pw if s not in P],b):
                    if any(abs(s[0]-K[0])==1 and s[1]==K[1]+1 for s in Q): continue
                    f=int(a==1 and b==1 and P[0][0]==Q[0][0] and Q[0][1]>P[0][1]); base=Fr(1)
                    for s in P:
                        if abs(s[0]-D[0])==1 and s[1]==D[1]-1: base*=w['p']
                    pn=set(P)|set(Q)|{D}; vis=[]
                    for r in ray:
                        v=[]
                        for s in r:
                            if s in pn: break
                            v.append(s)
                        vis.append(v)
                    first={s for v in vis for s in v}; fs=[s for s in fr if s not in pn]
                    s1=sum(kdw[s] for s in fs if s not in first)+w['l']*sum(kdw[s] for s in first); G[0,a,b,f]+=base; G[1,a,b,f]+=base*s1
                    if nm==2: # pairs: all ordered as products, corrected for two officers on one ray (only the nearer is first)
                        e=[kdw[s]*(w['l'] if s in first else 1) for s in fs]; S=sum(e); t=(S*S-sum(z*z for z in e))/2
                        for v in vis:
                            for i in range(len(v)):
                                for j in range(i+1,len(v)): t+=kdw[v[i]]*kdw[v[j]]*(w['l']-w['l']**2)
                        G[2,a,b,f]+=base*t
    ok=0;no=0
    for k,z in sorted(G.items()):
        if Fr(H[k],2**SH)==z: ok+=1
        else: no+=1; print('DIFF',km,k,float(Fr(H[k],2**SH)),float(z))
    print('king square',km,': equal',ok,'different',no,flush=True)
