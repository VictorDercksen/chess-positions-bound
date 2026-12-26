import collections
exec(open('stat1.py').read().split('N=0;tot=0')[0])
N=0;C=collections.Counter();P=collections.Counter();Cl=collections.Counter()
for line in open('../../bench/public.txt'):
    w,l,f=line.rstrip('\n').split(' ',2)
    if l!='L': continue
    N+=1
    b,t,c,e=f.split()
    if c!='-' or e!='-': continue
    g=parse(b); inv={v:k for k,v in g.items() if v in 'Kk'}
    nm=len(g)
    de=0
    for s in (0,1):
        cnt=collections.Counter()
        for (x,y),v in g.items():
            if v.isupper()==(s==0):
                k=v.lower()
                if k=='b': k='b%d'%((x+y)%2)
                cnt[k]+=1
        for k,bb in (('q',1),('r',2),('n',2),('b0',1),('b1',1)): de+=max(0,bb-cnt[k])
    if nm!=28 or de: continue
    nw=sum(v.isupper() for v in g.values())
    wr=rays(g,inv['K'],True); br=rays(g,inv['k'],False)
    words=[''.join(g[(x,y)] for y in range(8) if g.get((x,y),'x') in 'Pp') for x in range(8)]
    # pair test
    def okp(a,b):
        s={('p',u) for u in('','P','PP')}|{('',u) for u in('','P','PP')}|{(u,v) for u in ('','p','pp') for v in ('','P')}
        return (a,b) in s or (b,a) in s
    pairs=all(okp(words[i],words[i+1]) for i in (0,2,4,6))
    np_=sum(map(len,words))
    C['F1']+=1; P[np_]+=1; Cl[nw]+=1
    if pairs: C['F1 pairs']+=1
    if wr is None or br is None: continue
    C['F1 nocheck']+=1
    if not pairs: continue
    C['F1p nocheck']+=1
    if np_<=4: C['F1p nocheck <=4 pawns']+=1
    if np_<=5: C['F1p nocheck <=5 pawns']+=1
    a=wr+br
    bad=[s for s in a if s[0] in('ownfix','enfix')]; op=[s for s in a if s[0]=='open']; sl=[s for s in a if s[0]=='slide']
    if not bad: C['A: no bad']+=1
    if not bad and all(s[1]==1 for s in op): C['B: open len1 only']+=1
    if not bad and all(s[1]<=2 for s in op): C['B2: open len<=2 only']+=1
    if not bad and not op: C['C: no open']+=1
    if len(bad)<=1: C['<=1 bad']+=1
    if not bad and np_<=4: C['A,<=4p']+=1
    if not bad and np_<=5: C['A,<=5p']+=1
    if not bad and any(s[0]=='slide' for s in wr) and any(s[0]=='slide' for s in br): C['A, tempo both']+=1
    dx=abs(inv['K'][0]-inv['k'][0]);dy=abs(inv['K'][1]-inv['k'][1])
    if not bad and max(dx,dy)>=3: C['A, dist>=3']+=1
    if not bad and max(dx,dy)>=4: C['A, dist>=4']+=1
print(N,sorted(P.items()),sorted(Cl.items()))
for k,v in C.items(): print(k,v,round(v/N,5), '%.2e'%(v/N*4.82e44))
