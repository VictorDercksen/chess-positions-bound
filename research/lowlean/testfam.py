# Random members of the family: explicit games, replayed with the independent rules of tracks/lower/rules.py
import sys, random
sys.path.insert(0,'/home/claude/r3/tracks/lower')
import rules, gen, prol
lines=[l for f in sys.argv[2:] for l in open(f)]; line=max(lines,key=lambda l:float(l.split()[0])); c=gen.parse(line)
S,Z,ents,V=gen.build(c); ms,_,_,_=prol.find(c,160); L='NBRQPK'
b=[None]*64
for s,(a,k) in prol.initial().items(): b[s]=(a,L[k])
p0=(tuple(b),0,frozenset({('k',0),('q',0),('k',1),('q',1)}),None)
def mv(p,x,y,k):
    m=(x,y,k); assert m in set(rules.pseudo(p)),(m,p); q=rules.apply(p,m); assert rules.king_safe(q[0],p[1]); return q
for x,y,k in ms: p0=mv(p0,x,y,None if k is None else L[k])
rng=random.Random(5); n=int(sys.argv[1]); plies=[]; seen=set()
# counts per level for uniform sampling
T=[None]*(len(ents)+1); T[len(ents)]=[1]*Z
def opts(i,q):
    t,own,gs=ents[i]; o=[(q,None,None)]
    if own is not None and not (q//S[own][3]%S[own][4]>S[own][5]): return o
    for a,ps in gs:
        for j,path in ps:
            s=S[j]
            if q//s[3]%s[4]==s[5]: o.append((q+s[3],a,(j,path))); break
    return o
for i in range(len(ents)-1,-1,-1): T[i]=[sum(T[i+1][o[0]] for o in opts(i,q)) for q in range(Z)]
print('uniform sampling, total',8*T[0][0],'game to the base',len(ms))
for r in range(n):
    p=p0; q=0; cnt=len(ms); want={}
    for i,(t,own,gs) in enumerate(ents):
        os=opts(i,q); u=rng.randrange(T[i][q])
        for o in os:
            if u<T[i+1][o[0]]: break
            u-=T[i+1][o[0]]
        q2,a,d=o
        if a is None: want[t]=p[0][t]; q=q2; continue
        x=S[d[0]][0]
        for y in d[1]:
            if p[1]!=a[0]:
                tm=c['tw'] if p[1]==0 else c['tb']; z=[z for z in tm if p[0][z]][0]; w=[w for w in tm if w!=z][0]; p=mv(p,z,w,None); cnt+=1
            pr=L[a[1]] if p[0][x][1]=='P' and y//8 in (0,7) else None
            p=mv(p,x,y,pr); cnt+=1; x=y
        want[t]=(a[0],L[a[1]]); q=q2
    assert all(p[0][t]==w for t,w in want.items()) and not p[2] and p[3] is None
    plies.append(cnt); seen.add(p[0])
print('members',n,'distinct',len(seen),'plies min/max',min(plies),max(plies),'men',sum(x is not None for x in p[0]))
print('\n'.join(''.join('.' if not x else (x[1] if x[0]==0 else x[1].lower()) for x in p[0][8*y:8*y+8]) for y in range(7,-1,-1)))
