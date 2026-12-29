# number of vectors R_j[key] needed in the recursion over the officers at M's king
import sys,collections
sys.setrecursionlimit(100000)
tup=collections.defaultdict(set)
for l in open('propose/table_E.txt'):
    n,a,b,cap,v=map(int,l.split())
    if n>=19 and cap<=n-12: tup[n].add((8-a,8-b,cap,v))
def norm(t,st,A,M,C):
    # state st=(q,r,n,d,l) saturated start of black; zero -> None
    if A<0 or M<0 or C<0: return None
    A=min(A,C);M=min(M,C);C=min(C,A+M); s=sum(st)
    if t+s>14+C or t+s>A+M+14: return None
    return (t,st,A,M,C)
CAP=(1,2,2,1,1)
def add(st,A,M,C,k):
    st=list(st)
    if st[k]<CAP[k]: st[k]+=1; return tuple(st),A,M,C
    return tuple(st),A,M-1,C-1
seen={}; ops=collections.Counter(); cnt=collections.Counter(); base=set()
def need(j,key,cp):
    # j=(o0,o1,g,h)
    if key is None: return
    if (sum(j)>key[0]): return
    kk=(j,key,cp if j[2]+j[3]>0 else -1)
    if kk in seen: return
    seen[kk]=1; t,st,A,M,C=key
    if j==(0,0,0,0): base.add(key); return
    o0,o1,g,h=j
    if h: jj=(o0,o1,g,h-1); L=[2]; st0='h'
    elif g: jj=(o0,o1,g-1,h); L=[3 if cp==0 else 4,0]; st0='g'
    elif o1: jj=(o0,o1-1,0,0); L=[1,0]; st0='o'
    else: jj=(o0-1,0,0,0); L=[1,0]; st0='o'
    cnt[st0]+=1
    need(jj,key,cp)
    for k in L: need(jj,norm(t-1,*add(st,A,M,C,k)),cp)
rows=0
for n in sorted(tup):
    T=set((A,M,C) for A,M,C,v in tup[n])
    for A,M,C in T:
        for o0 in range(5):
            for o1 in range(5-o0):
                for g in range(5):
                    for h in range(9):
                        if o0+o1+g+h>n: continue
                        for cp in (0,1): need((o0,o1,g,h),norm(n,(0,)*5,A,M,C),cp); rows+=1
    print(n,len(T),'rows so far',rows,'vectors',len(seen),'base',len(base),flush=True)
sz=lambda t: (t+1)*150*10
print(cnt); print('bytes of all R vectors %.2f GB, base %.2f GB'%(sum(sz(k[1][0]-sum(k[0])) for k in seen)/1e9,sum(sz(k[0]) for k in base)/1e9))
# products for base: sum over d (d0,d1), e
p=0; T0=set()
for t,st,A,M,C in base:
    s=sum(st)
    for D in range(max(0,t-15),16):
        k=t-D
        for e in range(max(0,D+s-7),min(M,C)+1):
            E=min(A,C-e)
            if E<max(0,k-7): continue
            p+=D+1; T0.add((t,D,E))
print('base products %.3g'%p,'T0 vectors',sum(D+1 for _,D,_ in T0),'bytes %.2f GB'%(sum((D+1)*sz(t) for t,D,_ in T0)/1e9))
import pickle; pickle.dump((base,T0),open('keys.pkl','wb'))
