# recursion over the officers at M's king in packed numbers; validation against exd.out
import sys,time,collections,pickle
sys.setrecursionlimit(10000)
from math import comb
W=80; B=1<<W
I=[(a,b,g,h) for a in range(4) for b in range(4-a) for g in range(3) for h in range(5)]; I.sort(key=lambda x:(sum(x),x)); NI=len(I)
WM={}
for l in open('wm.txt'): x=list(map(int,l.split())); WM[tuple(x[:6])]=x[6:]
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
T0c={}
def T0(t,d0,d1,E):
    k=(t,d0,d1,E)
    if k in T0c: return T0c[k]
    v=0
    for q,i in enumerate(I):
        F=t-sum(i)
        for F0 in range(F+1):
            s=0
            for w,i1,b0,b1 in SUB[q]:
                f0=d0-b0; f1=d1-b1
                if f0<0 or f1<0 or f0>F0 or f1>F-F0: continue
                z=WM.get(i1+(F0-f0,F-F0-f1))
                if z: s+=w*comb(F0,f0)*comb(F-F0,f1)*z[E]
            if s: v+=s<<(W*(150*F0+q))
    T0c[k]=v; return v
base,_=pickle.load(open('keys.pkl','rb'))
def U(t,st,A,M,C):
    s=sum(st); v=0
    for D in range(max(0,t-15),16):
        k=t-D
        for e in range(max(0,D+s-7),min(M,C)+1):
            E=min(A,C-e)
            if E<max(0,k-7): continue
            for d0 in range(D+1):
                b=BL[st+(d0,D-d0)][e] if D<=15 else 0
                if b: v+=b*T0(t,d0,D-d0,E)
    return v
CAP=(1,2,2,1,1)
def add(st,A,M,C,k):
    if st[k]<CAP[k]: return tuple(x+(z==k) for z,x in enumerate(st)),A,M,C
    return st,A,M-1,C-1
def norm(t,st,A,M,C):
    if A<0 or M<0 or C<0: return None
    A=min(A,C);M=min(M,C);C=min(C,A+M); s=sum(st)
    if t+s>14+C: return None
    return (t,st,A,M,C)
mask=[sum(((B-1)<<(W*(150*F0+q))) for q,i in enumerate(I) for F0 in range(27) if sum(i)+F0<=m) for m in range(27)]
Uc={}; Rc={}; nops=0
def R(js,key):
    global nops
    if key is None: return 0
    if len(js)>key[0]: return 0
    if not js:
        if key not in Uc: Uc[key]=U(*key)
        return Uc[key]
    k0=(js,key)
    if k0 in Rc: return Rc[k0]
    (f,c),rest=js[0],js[1:]; t,st,A,M,C=key
    v=R(rest,key)
    v=(v>>(W*150)) if c==0 else v&mask[t-len(js)]
    for k in {'h':[2],'g':[3+c,0],'o':[1,0]}[f]:
        v-=R(rest,norm(t-1,*add(st,A,M,C,k))); nops+=1
    assert v>=0
    Rc[k0]=v; nops+=1; return v
if __name__=='__main__':
    ns=list(map(int,sys.argv[1:]))
    WL=[.92,.905,.89]; WH=[.96,.945,.945]; TO=[2,3,3,4,4,4];TG=[1,2,2,4,4,4];TH=[2,3,4,4,6,8]
    ex={}
    for l in open('exd.out'):
        x=l.split(); ex[tuple(map(int,x[:6]))]=float(x[6])
    tup=[tuple(map(int,l.split())) for l in open('propose/table_E.txt')]
    for n in ns:
        t0=time.time(); w=0; nr=0
        for (m,a,b,cap,v) in tup:
            if m!=n or cap>n-12: continue
            mx=collections.defaultdict(float); key=norm(n,(0,)*5,8-a,8-b,cap)
            for o0 in range(5):
                for o1 in range(5-o0):
                    for g in range(5):
                        for h in range(9):
                            if o0+o1+g+h>n: continue
                            for cp in (0,1):
                                r=R((('h',1-cp),)*h+(('g',cp),)*g+(('o',1),)*o1+(('o',0),)*o0,key); nr+=1
                                wj=1/(.75**(o0+o1+g)*.875**h); p=0
                                gs=[q for q,tm in enumerate((0,2,5)) if o0+o1<=TO[tm] and g<=TG[tm] and h<=TH[tm]]
                                by=r.to_bytes((r.bit_length()+7)//8+10,'little')
                                top=[0]*150
                                for p in range(0,len(by)//10):
                                    z=int.from_bytes(by[10*p:10*p+10],'little')
                                    if z>top[p%150]: top[p%150]=z
                                for q in range(150):
                                    if top[q]:
                                        i=I[q]
                                        for td in range(3):
                                            if i[0]+i[1]<=TO[td] and i[2]<=TG[td] and i[3]<=TH[td]:
                                                x=top[q]*wj/(WL[td]**(i[0]+i[1]+i[2])*WH[td]**i[3])
                                                for gg in gs: mx[gg,td]=max(mx[gg,td],x)
            for (gg,td),x in mx.items(): w=max(w,abs(x/ex[n,a,b,cap,gg,td]-1))
        print('n',n,'rows',nr,'largest deviation from exd',w,'ops',nops,'R',len(Rc),'U',len(Uc),'T0',len(T0c),'time %.0f'%(time.time()-t0),flush=True)
        Rc.clear()
