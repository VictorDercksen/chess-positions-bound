exec(open('comp.py').read().split("from collections")[0])
from collections import Counter,deque
import os
T=set()
for i in range(10**6):
    fn=f'nodes/T{k}_{i}.txt'
    if not os.path.exists(fn):break
    for l in open(f'nodes/P{k}_{i}.txt'):
        t=l.split();w,p=int(t[1],16),int(t[2],16);break
    for l in open(fn):
        t=l.split()
        if t[0]=='c':E.append(((w,p,int(t[1]),int(t[2])),(int(t[5],16),int(t[6],16),int(t[3]),int(t[4]))));continue
        for f in range(4):T.add(tr((w,p,int(t[1]),int(t[2])),f))
hom=lambda w,p:not(w&~0xFF00) and not(p&~0x00FF000000000000)
nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
H=Counter()
for n in T:
    if hom(n[0],n[1]):H[(nm(n[2]),nm(n[3]))]+=1
print('transitive',len(T),'home nodes transitive in all sets:',[x for x in H.items() if x[1]>=14][:60])
print('a1a8',H[('a1','a8')],'h1h8',H[('h1','h8')])
def reach(tg,use):
    R={};Q=deque()
    into={}
    for a,b in E:
        for f in range(4):
            x,y=tr(a,f),tr(b,f)
            into.setdefault(y,[]).append(x)
            if use and x[:2]==y[:2] and y in full and y in T: into.setdefault(x,[]).append(y)  # y transitive: y -> x by reversal
    seen=set(n for n in full if tg(n));Q=deque(seen)
    while Q:
        y=Q.popleft()
        for x in into.get(y,[]):
            if x in full and x not in seen:seen.add(x);Q.append(x)
    return seen
for nmz,tg in (('a1a8',lambda n:hom(n[0],n[1]) and (n[2],n[3])==(0,56)),('a1a8,h1h8',lambda n:hom(n[0],n[1]) and (n[2],n[3]) in((0,56),(7,63))),('any trans home',lambda n:hom(n[0],n[1]) and n in T)):
    for u in (0,1):print(nmz,'reverse' if u else 'direct',len(reach(tg,u))/len(full))
S=reach(lambda n:hom(n[0],n[1]) and (n[2],n[3]) in((0,56),(7,63)),1)
A=Counter();G=Counter();TT=Counter()
for n in full:
    if n[0]:s=lz=(n[0]).bit_length()-1;A[nm(s)]+=1;G[nm(s)]+=n in S;TT[nm(s)]+=n in T
for r in range(6,0,-1):print(' '.join('%s %3d/%3d t%3d'%(nm(r*8+f),G[nm(r*8+f)],A[nm(r*8+f)],TT[nm(r*8+f)]) for f in range(8)))
for q in('h2','d2','e4','h5'):
    bad=[(nm(n[2]),nm(n[3])) for n in full if n[0]==1<<('abcdefgh'.index(q[0])+8*(int(q[1])-1)) and n not in S];print(q,len(bad),Counter(x[0] for x in bad).most_common(8),Counter(x[1] for x in bad).most_common(8),bad[:20])
print('----')
out={}
for a,b in E:
    for f in range(4):out.setdefault(tr(a,f),set()).add(tr(b,f))
for pw in (1<<11,1<<8,1<<9,1<<10):
    F=[n for n in full if n[0]==pw]
    # strongly connected structure within the pawn set: sizes of undirected comps
    par={n:n for n in F}
    for n in F:
        for m in out.get(n,()):
            if m in par:par[fd(n)]=fd(m)
    C=Counter(fd(n) for n in F);print(nm(pw.bit_length()-1),len(F),C.most_common(6))
    for r,c in C.most_common(4):
        print('  ',c,'contains',[(nm(x),nm(y)) for x,y in((0,56),(7,63),(56,0),(63,7),(0,7),(7,0),(0,63),(63,0),(7,56),(56,7),(56,63),(63,56)) if (pw,0,x,y) in par and fd((pw,0,x,y))==r])
    print('   a1a8 node',(pw,0,0,56) in full,'h1h8',(pw,0,7,63) in full)
print('=====')
import itertools
ed=lambda s:s%8 in(0,7) or s//8 in(0,7)
D=lambda a,b:max(abs(a%8-b%8),abs(a//8-b//8))
for w,p in ((1<<11,0),(1<<8,0)):
    F=[n for n in full if n[0]==w and n[1]==p];par={n:n for n in F}
    for n in F:
        for m in out.get(n,()):
            if m in par:par[fd(n)]=fd(m)
    A=fd((w,p,0,56));B=fd((w,p,56,0));L=[]
    for n in F:
        if fd(n)!=A:continue
        for i in(2,3):
            for t in range(64):
                if ed(t) and D(t,n[i])==1:
                    m=list(n);m[i]=t;m=tuple(m)
                    if m in par and fd(m)==B:L.append((nm(n[2])+nm(n[3]),nm(m[2])+nm(m[3]),n in T,m in T))
    print(nm(w.bit_length()-1),len(L),L)
