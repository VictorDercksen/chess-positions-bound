import numpy as np
exec(open('blindfit.py').read().split("f=lambda k")[0])
w=[.75,.875,.90625,.953125,.875]; q=np.loadtxt('out/p8_B5L.00002.txt',dtype=int)
off=np.cumsum(np.r_[0,q[:,4]+1]); P=np.stack([np.fromfile('out/B2.%d.bin'%k).reshape(11,-1,16)[0,:,0] for k in range(64)]).sum(0)
H={}
for i,(a,b,f,Tm,mm) in enumerate(q):
    for n in range(min(mm,Tm)+1):
        cap=min(38+f-2*a-2*b-n,16-a-b)
        if cap<0 or n>30: continue
        H[n,a,b,cap]=H.get((n,a,b,cap),0)+P[off[i]+n]
Z=X(w); dp=0;ex=0
for t in u:
    s=(key==t).all(1)&ok; c=(N[s]/Z[s]).max(); dp+=4*c*H[tuple(int(x) for x in t)]
# share and size of the same tuples in the bench sample
import collections
T0=8726713169886222032347729969256422370854716254; L0=[l.split() for l in open('/home/claude/r3/bench/public.txt')]; k5=np.loadtxt('k5.txt')*np.loadtxt('c1.txt'); S=set(tuple(int(x) for x in t) for t in u); hit=0;al=0;h2=0
for x,k in zip(L0,k5):
    if not k or x[-1]!='-' or x[-2]!='-': continue
    wt=float(x[0]); rows=x[2].split('/'); g=[]
    for r in rows: g.append(''.join('.'*int(c) if c.isdigit() else c for c in r))
    if x[3]=='w': g=[r.swapcase() for r in g[::-1]]
    a=sum(r.count('P') for r in g);b=sum(r.count('p') for r in g);n=sum(ch.isalpha() for r in g for ch in r)-2-a-b;f=0
    for c in range(8):
        v=0
        for r in g[::-1]:
            if r[c]=='P': v+=1
            elif r[c]=='p' and v: v-=1;f+=1
    al+=wt
    if (n,a,b,min(38+f-2*a-2*b-n,16-a-b)) in S: hit+=wt;h2+=wt*wt
print('share of the 30 tuples in the set %.4f; DP bound on them %.4e; exact size there (bench) %.4e +- %.1e; ratio %.4f; sample loss %.4f'%(hit/al,dp,hit/len(L0)*T0,1.96*h2**.5/len(L0)*T0,dp/(hit/len(L0)*T0),loss([w])))
print('extrapolated plain bound: %.4e (ratio x 7.525e44)'%(dp/(hit/len(L0)*T0)*7.525e44), ' or by sample loss %.4e'%(loss([w])*7.525e44))
print('largest value of a digit, sum over all: 2^%.1f'%np.log2(P.sum()))
