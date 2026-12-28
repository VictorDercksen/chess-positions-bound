# exact integer check of the frozen data (r6final2) for n >= 19, cap <= n - 12: all class vectors, all colour splits. proto2.py MU n...   MU 0: S1, 1: pawn + mark, 2: two marks
import sys,time,collections,pickle
import numpy as np
sys.setrecursionlimit(10000)
from math import comb
MU=int(sys.argv[1]); O='/home/claude/r3/r6final2/'
W=80; B=1<<W; NI=675
I=[(a,b,g,h) for a in range(5) for b in range(5-a) for g in range(5) for h in range(9)]; I.sort(key=lambda x:(sum(x),x)); assert len(I)==NI
WM={}
for l in open(f'wm_{MU}.txt'): x=list(map(int,l.split())); WM[tuple(x[:6])]=x[6:]
BL={}
for l in open('bl.txt'): x=list(map(int,l.split())); BL[tuple(x[:7])]=x[7:]
SUB=[]
for (a,b,g,h) in I:
    r=[]
    for a1 in range(a+1):
        for b1 in range(b+1):
            for g1 in range(g+1):
                for h1 in range(h+1): r.append((comb(a,a1)*comb(b,b1)*comb(g,g1)*comb(h,h1),(a1,b1,g1,h1),a-a1+g-g1,b-b1+h-h1))
    SUB.append(r)
# lifted table: PW[q][b0,b1,x0,x1][E]
LFT=[]
for q in range(NI):
    d=collections.defaultdict(lambda:[0]*9)
    for w,i1,b0,b1 in SUB[q]:
        for x0 in range(16-sum(i1)):
            for x1 in range(16-sum(i1)-x0):
                z=WM.get(i1+(x0,x1))
                if z:
                    v=d[b0,b1,x0,x1]
                    for e in range(9): v[e]+=w*z[e]
    r=collections.defaultdict(list)
    for (b0,b1,x0,x1),v in d.items(): r[b0+b1+x0+x1,x0+x1].append((b0,b1,x0,x1,v))
    LFT.append(d)
BYQ=[collections.defaultdict(list) for _ in range(NI)]
for q in range(NI):
    for (b0,b1,x0,x1),v in LFT[q].items(): BYQ[q][x0+x1].append((b0,b1,x0,x1,v))
T0c={}
def T0(t,d0,d1,E):
    k=(t,d0,d1,E)
    if k in T0c: return T0c[k]
    bt=bytearray(10*27*NI)
    for q,i in enumerate(I):
        F=t-sum(i)
        if F<0: break
        acc={}
        # F0-f0 = x0, F1-f1 = x1, f0 = d0-b0, f1 = d1-b1
        for b0 in range(min(d0,i[0]+i[2])+1):
            f0=d0-b0
            for b1 in range(min(d1,i[1]+i[3])+1):
                f1=d1-b1
                if f0+f1>F: continue
                for x0 in range(F-f0-f1+1):
                    z=LFT[q].get((b0,b1,x0,F-f0-f1-x0))
                    if z and z[E]: F0=x0+f0; acc[F0]=acc.get(F0,0)+comb(F0,f0)*comb(F-F0,f1)*z[E]
        for F0,s in acc.items(): p=10*(NI*F0+q); bt[p:p+10]=s.to_bytes(10,'little')
    v=int.from_bytes(bt,'little'); T0c[k]=v; return v
def U(t,st,A,M,C):
    s=sum(st); v=0
    for D in range(max(0,t+MU-15),16):
        k=t+MU-D
        if t-D<0: continue
        for e in range(max(0,D+s-7),min(M,C)+1):
            E=min(A,C-e)
            if E<max(0,k-7): continue
            for d0 in range(D+1):
                z=BL.get(st+(d0,D-d0))
                if z and z[e]: v+=z[e]*T0(t,d0,D-d0,E)
    return v
CAP=(1,2,2,1,1)
def add(st,A,M,C,k):
    if st[k]<CAP[k]: return tuple(x+(z==k) for z,x in enumerate(st)),A,M,C
    return st,A,M-1,C-1
def norm(t,st,A,M,C):
    if A<0 or M<0 or C<0: return None
    A=min(A,C);M=min(M,C);C=min(C,A+M); s=sum(st)
    if t+MU+s>14+C: return None
    return (t,st,A,M,C)
mask=[sum(((1<<(W*sum(1 for i in I if sum(i)+F0<=m)))-1)<<(W*NI*F0) for F0 in range(27)) for m in range(27)]
Uc={}; Rc={}; size=0
def R(js,key):
    global size
    if key is None or len(js)>key[0]: return 0
    if not js:
        if key not in Uc: Uc[key]=U(*key)
        return Uc[key]
    k0=(js,key)
    if k0 in Rc: return Rc[k0]
    (f,c),rest=js[0],js[1:]; t,st,A,M,C=key
    v=R(rest,key)
    v=(v>>(W*NI)) if c==0 else v&mask[t-len(js)]
    for k in {'h':[2],'g':[3+c,0],'o':[1,0]}[f]: v-=R(rest,norm(t-1,*add(st,A,M,C,k)))
    assert v>=0
    Rc[k0]=v; size+=v.bit_length()//8; return v
TO=[2,3,3,4,4,4];TG=[1,2,2,4,4,4];TH=[2,3,4,4,6,8]; L=np.longdouble
wt={}
for l in open(O+'weights.txt'):
    x=l.split()
    if x and x[0]=='S1' and x[1]=='kd': wt[int(x[2])]=(L(round(float(x[3])*1000))/1000,L(round(float(x[4])*1000))/1000)
iv=np.array(I)
WI=np.zeros((6,NI),dtype=L)
for d in range(6):
    a,h=wt[d] if MU==0 else (L(49)/64,L(7)/8); ok=(iv[:,0]+iv[:,1]<=TO[d])&(iv[:,2]<=TG[d])&(iv[:,3]<=TH[d])
    WI[d]=np.where(ok,a**(iv[:,0]+iv[:,1]+iv[:,2])*h**iv[:,3],L(np.inf))
RR={0:L(1),1:L(74)/10,2:L(40)}[MU]
tab={};fac={}
for mi,m in enumerate('EI'):
    for l in open(O+f'table_{m}.txt'): x=list(map(int,l.split())); tab[(mi,)+tuple(x[:4])]=x[4]
    for l in open(O+('factors' if MU==0 else 'marks')+f'_{m}.txt'): x=list(map(int,l.split())); fac[{0:0,2:1,5:2}[x[0]],x[1],x[2]]=x[3]
JS=[(o0,o1,g,h) for o0 in range(5) for o1 in range(5-o0) for g in range(5) for h in range(9)]
P2=L(2)**64
for n in map(int,sys.argv[2:]):
    t0=time.time(); worst=L(0); nr=0; bad=0; t=n-MU; dg=0
    for (mi,m,a,b,cap) in sorted(tab):
        if mi or m!=n or cap>n-12: continue
        key=norm(t,(0,)*5,8-a,8-b,cap)
        if key is None: continue
        c=[L(tab[q,n,a,b,cap]//(1<<40))*L(1<<40)+L(tab[q,n,a,b,cap]%(1<<40)) for q in (0,1)]
        lim=[[L(fac[gg,d,n])*c[d//3]*RR*WI[d]/L(1<<20) for d in range(6)] for gg in range(3)]
        for (o0,o1,g,h) in JS:
            if o0+o1+g+h>t: continue
            gs=[q for q,tm in enumerate((0,2,5)) if o0+o1<=TO[tm] and g<=TG[tm] and h<=TH[tm]]
            wj=L(3)/4; wj=wj**(o0+o1+g)*(L(7)/8)**h
            for cp in (0,1):
                r=R((('h',1-cp),)*h+(('g',cp),)*g+(('o',1),)*o1+(('o',0),)*o0,key); nr+=1
                if size>700<<20: Rc.clear(); size=0
                if r==0: continue
                nb=(r.bit_length()+7)//8; nb=(nb+9)//10*10; by=np.frombuffer(r.to_bytes(nb,'little'),dtype=[('a','<u8'),('b','<u2')])
                v=by['b'].astype(L)*P2+by['a'].astype(L); dg+=len(v)
                k=-(-len(v)//NI); z=np.zeros(k*NI,dtype=L); z[:len(v)]=v; top=z.reshape(k,NI).max(0)/wj
                for gg in gs:
                    for d in range(6):
                        x=(top/lim[gg][d]).max()
                        if x>worst: worst=x
                        if x>1-1e-9: bad+=1
    print('MU',MU,'n',n,'rows',nr,'violations',bad,'largest ratio',worst,'U',len(Uc),'T0',len(T0c),'digits',dg,'time %.0f'%(time.time()-t0),flush=True)
    Rc.clear(); size=0
