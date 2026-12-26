import collections
def sy(s,g):
    x,y=s%8,s//8
    if g&1:x=7-x
    if g&2:y=7-y
    if g&4:x,y=y,x
    return y*8+x
E=[s for s in range(64) if s%8 in(0,7) or s//8 in(0,7)]
ch=lambda a,b:max(abs(a%8-b%8),abs(a//8-b//8))
N=[(a,b) for a in E for b in E if ch(a,b)>=3]
D=collections.defaultdict(set);stuck=collections.defaultdict(lambda:[])
for l in open('steps.txt'):
    a,a2,b,*T,s1,s2=map(int,l.split())
    for g in range(8):
        A,A2,B=sy(a,g),sy(a2,g),sy(b,g)
        D[(A,B)].add((A2,B));D[(B,A)].add((B,A2))   # either king may be the walker
        for P,s in (((A,B),s1),((A2,B),s2),((B,A),s1),((B,A2),s2)): stuck[P].append(bin(s).count('1'))
free={n for n in N if stuck[n] and min(stuck[n])==0}
# undirected components of stuck-free nodes via directed paths
def reach(n):
    S={n};q=[n]
    for u in q:
        for v in D[u]:
            if v not in S:S.add(v);q.append(v)
    return S
hub=(0,56);R=reach(hub)
und=collections.defaultdict(set)
RF={n:reach(n) for n in N}
comp={hub};ch2=True
while ch2:
    ch2=False
    for n in free:
        if n in comp: continue
        if RF[n]&comp&free or any(n in RF[m] for m in comp): comp.add(n);ch2=True
good=[n for n in N if n in comp or RF[n]&comp]
nm=lambda s:'abcdefgh'[s%8]+str(s//8+1)
print(len(N),'free',len(free),'component',len(comp),'good',len(good))
def can(n): return min(min((sy(n[0],g),sy(n[1],g)),(sy(n[1],g),sy(n[0],g))) for g in range(8))
bad=collections.Counter(can(n) for n in N if n not in good);print('bad classes',[(nm(a)+nm(b),c) for (a,b),c in sorted(bad.items())])
dirhub=[n for n in N if hub in RF[n]];print('directed path to hub:',len(dirhub));
bad=collections.Counter(can(n) for n in N if hub not in RF[n]);print([(nm(a)+nm(b),c) for (a,b),c in sorted(bad.items())])
cor=[n for n in N if n[0] in(0,7,56,63) and n[1] in (0,7,56,63)];print('corner pairs reach hub',sum(hub in RF[n] for n in cor),len(cor))
