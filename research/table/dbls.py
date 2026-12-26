import numpy as np,collections
k5=np.loadtxt('../joint/k5.txt',dtype=int)*np.loadtxt('../joint/c1.txt',dtype=int)
L=[l.split() for l in open('/home/claude/r3/bench/public.txt')]
LD=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(1,-1),(-1,1),(-1,-1)]; ND=[(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]
hist=collections.Counter(); full=0; m=0; types=collections.Counter(); wl=[0.0]*4; F0=collections.Counter()
for x,k in zip(L,k5):
    if not k or x[-1]!='-' or x[-2]!='-': continue
    B={}
    for y,r in enumerate(x[2].split('/')):
        c=0
        for ch in r:
            if ch.isdigit(): c+=int(ch)
            else: B[c,7-y]=ch; c+=1
    M='K' if x[3]=='b' else 'k'; D='k' if M=='K' else 'K'
    km=[s for s in B if B[s]==M][0]; kd=[s for s in B if B[s]==D][0]; off={s for s in B if B[s] not in 'KkPp'}
    f={};g={}
    for i,(a,b) in enumerate(LD):
        s=km
        while True:
            s=(s[0]+a,s[1]+b)
            if not(0<=s[0]<8 and 0<=s[1]<8): break
            if s in B:
                if s in off: f[s]='o' if i<4 else 'g'
                break
        s=(kd[0]+a,kd[1]+b)
        if s in off: g[s]='o' if i<4 else 'g'
    for a,b in ND:
        s=(km[0]+a,km[1]+b)
        if s in off: f[s]='h'
        s=(kd[0]+a,kd[1]+b)
        if s in off: g[s]='h'
    d=[s for s in f if s in g]; hist[len(d)]+=1; m+=1
    for s in d: types[f[s]+g[s]]+=1
    p=1
    for s in d: p*=1/(.9453 if g[s]=='h' else .9018)
    wl[0]+=p; F0[len(off)-len(set(f)|set(g))]+=1
print(m,hist,types,'mean factor if kd weight is dropped on doubles %.4f'%(wl[0]/m)); print(sorted(F0.items())[:6])
