# exact integer value of the plain part, one weight term, from three modular runs. exact.py DK CAP TAGBASE prime1 prime2 .. ; weights o=g=17/32, h=3/4 both sides
import sys,numpy as np
from fractions import Fraction as Fr
from fit import Cells,Tab,KIND,R
DK=int(sys.argv[1]);CAP=sys.argv[2];tag=sys.argv[3];ps=list(map(int,sys.argv[4:])); SH=113  # denominators: 8 rays * 5 bits + 8 knight squares * 2 bits, both sides, 1 bit for the factor 1/2 of a slider checker
units=range(64); c=Cells(CAP); N=c.N
res=[]
for p in ps:
    s=np.zeros((5,N*16),dtype=object)
    acc=np.zeros((5,N*16),dtype=np.int64)
    for u in units:
        x=np.fromfile('out/%s_%d.%d.bin'%(tag,p,u)).reshape(11,N*16)[:5]; assert (x==np.round(x)).all() and np.abs(x).max()<=p; acc=(acc+x.astype(np.int64))%p
    res.append(acc)
M=1
for p in ps: M*=p
co=[M//p*pow(M//p,-1,p) for p in ps]; v=np.nonzero(c.v)[0]
P=[{} for _ in range(5)]
top=0
for st in range(5):
    for i in v:
        z=sum(int(r[st,i])*k for r,k in zip(res,co))*pow(2,SH,M)%M
        if z: P[st][int(i)]=z; top=max(top,z)
print('largest scaled coefficient 2^%.1f, modulus 2^%.1f (must be clearly larger)'%(np.log2(float(top)),np.log2(float(M))))
Q=1024 # denominators of the table
def table(fn,ring,k): # integers t with W(v;E) <= t/Q * X(v) for every class vector, X = (17/32)^(o+g) (3/4)^h
    T=Tab(fn,ring); C=[[0]*9 for _ in range(16)]
    for m in range(16):
        i,w=T.r[k,m]
        for q,y in zip(i,w):
            og=int(q[4]+q[5]+q[6]);h=int(q[7]); num=32**og*4**h;den=17**og*3**h
            for E in range(9):
                W=int(y[E]); assert W==y[E]; t=-((-Q*W*num)//den); C[m][E]=max(C[m][E],t)
        for E in range(1,9): C[m][E]=max(C[m][E],C[m][E-1])
    return C
CD=table('wtab2.bin',False,0); K_=[table('wtab2.bin',DK==1,k) for k in range(4)]
C0=[[max(K_[0][m][E],2*K_[1][m][E],2*K_[2][m][E]) for E in range(9)] for m in range(16)]; CN=K_[3]
def total(CMk):
    t=0;parts=[]
    for st in (0,4):
        s=0;C=CMk[st];memo={}
        for i,z in P[st].items():
            k=(int(c.a[i]),int(c.b[i]),int(c.m[i]),int(c.d[i]),int(c.cap[i])); a,b,m,d,cap=k
            if k not in memo:
                x=0;prev=0
                for e in range(0,9-a):
                    l=min(8-b,cap-e)
                    if l<0: break
                    x+=(C[m][e]-prev)*CD[d][l]; prev=C[m][e]
                memo[k]=x
            s+=z*memo[k]
        parts.append(s); t+=s
    D=2**SH*Q*Q; return -((-4*t)//D),[float(Fr(4*x,D)) for x in parts]
t,pp=total({0:C0,4:CN}); print('PLAIN (exact integer, both colours, mirror): %d = %.5e'%(t,t)); print('status 0 and slider or pawn check, knight check:',['%.3e'%x for x in pp])
spec=17427192505372142320513527550850706115703061
print('with castling and en passant bounded by Inv only (kernel track, exact): %d = %.5e'%(t+spec,t+spec))
