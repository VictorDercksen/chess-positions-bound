import sys,glob
k=int(sys.argv[1]);mir=lambda m:sum(1<<(z^7) for z in range(64) if m>>z&1);flp=lambda m:sum(1<<(z^56) for z in range(64) if m>>z&1)
def tr(K,f):
    w,p,a,b=K
    if f&1:w,p,a,b=mir(w),mir(p),a^7,b^7
    if f&2:w,p,a,b=flp(p),flp(w),b^56,a^56
    return (w,p,a,b)
def rep(K):
    best=min(range(4),key=lambda f:tr(K,f)[:2]);return tr(K,best)
par={}
def fd(x):
    while par[x]!=x:par[x]=par[par[x]];x=par[x]
    return x
# work in full frame: nodes of all four images
nodes=set();E=[]
for i in range(10**6):
    try:f=open(f'nodes/P{k}_{i}.txt')
    except:break
    for l in f:
        t=l.split()
        if t[0]=='P':w,p=int(t[1],16),int(t[2],16)
        elif t[0]=='n':cur=(w,p,int(t[1]),int(t[2]));nodes.add(cur)
        else:E.append((cur,(int(t[3],16),int(t[4],16),int(t[1]),int(t[2]))))
full=set()
for n in nodes:
    for f in range(4):full.add(tr(n,f))
for n in full:par[n]=n
for a,b in E:
    for f in range(4):
        x,y=tr(a,f),tr(b,f)
        if x in par and y in par:par[fd(x)]=fd(y)
from collections import Counter
C=Counter(fd(n) for n in full);print(len(full),'components',len(C),C.most_common(12))
nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
for r,c in C.most_common(8):
    m=[n for n in full if fd(n)==r];P=Counter((n[0],n[1]) for n in m)
    kk=Counter((nm(n[2])[0] if n[2]%8 in(0,7) else 'r'+nm(n[2])[1],nm(n[3])[0] if n[3]%8 in(0,7) else 'r'+nm(n[3])[1]) for n in m)
    ho=[(hex(w),hex(p)) for (w,p) in P if not(w&~0xFF00) and not(p&~0x00FF000000000000)]
    print(c,'pawn sets',len(P),'homes',ho[:6],kk.most_common(8))
