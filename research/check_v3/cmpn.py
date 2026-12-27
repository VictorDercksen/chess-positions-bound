import sys
from collections import Counter
def rd(fn,k):
    M={}
    for l in open(fn):
        h=l.split('|');t=tuple(map(int,h[0].split()[:3]));M[t]=[list(map(int,x.split())) for x in h[1:]]
    return M
def nm(s):return 'abcdefgh'[s%8]+str(s//8+1)
T=Counter();ex=Counter()
for f in range(4):
    own=rd('own%d.txt'%f,0)
    G=[rd('g%d%d.txt'%(f,g),1) for g in (0,1)]
    for l in open('/home/claude/r3/tracks/v3/v3a/g1_%d.txt'%f):
        t=l.split();k=tuple(map(int,t[:3]));nt=[int(t[4]),int(t[5])];N=[list(map(int,t[6:15])),list(map(int,t[15:24]))]
        best=None
        for g in G:
            if k not in g:continue
            r=[]
            for c in range(2):
                a,b=own[k][c],g[k][c]
                m=[max(x,y) for x,y in zip(a,b)]
                r.append((max(0,m[0]-1-nt[c]),max(0,m[1]-1),max(max(0,x-y) for x,y in zip(m[2:],N[c]))))
            v=max(sum(x) for x in r)
            if best is None or v<best[0]:best=(v,r)
        for c in range(2):T[(c,)+best[1][c]]+=1
        if best[0] and ex[f]<4:ex[f]+=1;print(nm(k[0])+nm(k[1])+nm(k[2]),best[1],'mine',own[k],[g.get(k) for g in G][:1],'author',nt,N)
for k,v in sorted(T.items()):print('side %d: excess of N %d, of QR %d, of number %d: %d'%(k+(v,)))
