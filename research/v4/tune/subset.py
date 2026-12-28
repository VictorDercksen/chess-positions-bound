# random pawn sets (representatives) and all sets on their way home; usage: subset.py k n seed dir -> list of indices as nodeF numbers them
import sys,random,itertools,os
k,n,seed,d=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
def mir(m):return sum(1<<(z^7) for z in m)
bb=lambda S:sum(1<<z for z in S)
def imgs(w,b):
    M=lambda S:frozenset(z^7 for z in S);F=lambda S:frozenset(z^56 for z in S)
    a=(w,b);c=(M(w),M(b));e=(F(b),F(w));return [a,c,e,(M(e[0]),M(e[1]))]
key=lambda p:(bb(p[0]),bb(p[1]))
V=[]
def go(fp,left,w,b):
    if not left: V.append((frozenset(w),frozenset(b)));return
    if fp==4: return
    go(fp+1,left,w,b)
    for x in range(2):
        for r in range(1,7):
            z=r*8+fp*2+x;go(fp+1,left-1,w+[z],b);go(fp+1,left-1,w,b+[z])
go(0,k,[],[])
rep=[];
for p in V:
    q=imgs(*p)
    if key(p)==min(key(x) for x in q): rep.append(p)
idx={key(p):i for i,p in enumerate(rep)}
rng=random.Random(seed)
# every set with the weight of its number of images
W=[len({key(x) for x in imgs(*p)}) for p in rep]
ch=[];
while len(ch)<n:
    p=rng.choices(rep,W)[0]
    if p not in ch: ch.append(p)
need=set();st=list(ch)
while st:
    p=st.pop();q=min(imgs(*p),key=key)
    if key(q) in need: continue
    need.add(key(q))
    for z in q[0]:
        if z>15: st.append((q[0]-{z}|{z-8},q[1]))
    for z in q[1]:
        if z<48: st.append((q[0],q[1]-{z}|{z+8}))
os.makedirs(d+'/cnt/nodesF',exist_ok=True);os.makedirs(d+'/run',exist_ok=True)
open(d+'/idx','w').write('\n'.join(str(idx[x]) for x in sorted(need))+'\n');open(d+'/sets%d.txt'%k,'w').write('\n'.join('%x %x'%key(p) for p in ch)+'\n')
print(len(rep),'representatives, chosen',n,'with ancestors',len(need))
