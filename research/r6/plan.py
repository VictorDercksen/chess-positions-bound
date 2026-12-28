# file operations of S2 per square of D's king: suffix states (rho) right of a cut, prefix states (lambda) left of it
P={}
for l in open('/home/claude/r3/r6final/patterns_4.txt'):
    if l[0]=='#': continue
    x=l.split(); f,r,ty=map(int,x[:3]); q=[tuple(map(int,x[i:i+3])) for i in range(4,len(x),3)]
    n=sum(1 for z in q if z[2] in(1,4))
    if n<2: continue   # x = y
    P.setdefault((f,r),[]).append((ty,float(x[3]),{8*a+b:c for a,b,c in q}))
print(sum(map(len,P.values())))
tot=0;mx=0;ts1=0
for k in sorted(P):
    Q=P[k]; F=lambda q,f:tuple(sorted((s,c) for s,c in q[2].items() if s//8==f))
    rho=[len({tuple(F(q,g) for g in range(f,8)) for q in Q}) for f in range(9)]   # suffix files >= f
    lam=[len({tuple(F(q,g) for g in range(0,f)) for q in Q}) for f in range(9)]   # prefix files < f
    best=min((sum(rho[f] for f in range(c,8) if f<=k[0]+4)+sum(lam[f+1] for f in range(c) if f<=k[0]+4),c) for c in range(9))
    nf=min(8,k[0]+5); tot+=best[0]; ts1+=nf; mx=max(mx,max(rho[f] for f in range(best[1],8)))
    print(k,len(Q),'rho',rho,'lam',lam,'ops',best)
print('ops per file',tot/ts1,'sum',tot,'max',mx)
