# plain description of the proved family from the generated Lean files (for REPORT.md section 2)
import re,sys
sys.argv=['x','0','0']
src=open('/home/claude/r3/tracks/lowlean/testfam.py').read(); exec(src[:src.index("rng=random.Random")])
n=lambda z:'abcdefgh'[z%8]+str(z//8+1); NM={'N':'knight','B':'bishop','R':'rook','Q':'queen','P':'pawn'}
print('T',[n(z) for z in T])
for c in (0,1):
    print(['White','Black'][c]+': '+', '.join('%s %s'%(NM[m[1]],n(p)) for i,(p,m) in sorted(K[0].items()) if m[0]==c))
print('order',' '.join(n(order[i]) for i in range(L)))
print('moves',', '.join('%s %s %s to %s'%(['White','Black'][K[lev[i]['K']][lev[i]['r']][1][0]],NM[K[lev[i]['K']][lev[i]['r']][1][1]],n(K[lev[i]['K']][lev[i]['r']][0]),n(K[lev[i]['K1']][lev[i]['r']][0])) for i in range(L) if lev[i]['r'] is not None))
nodes=sum(lev[i]['n'] for i in range(L)); print('nodes',nodes,'max',max(lev[i]['n'] for i in range(L)),'paths',sum(len(h) for i in range(L) for _,h in gs[i])+sum(len(x) for x in mv.values()),'groups',sum(len(gs[i]) for i in range(L)))
steps=sum(len(x[3]) for i in range(L) for _,h in gs[i] for x in h)+sum(len(x[3]) for h in mv.values() for x in h); print('steps',steps,'root',B(V[0],144,0)>>32)
print('contents by square:',' | '.join(n(order[i])+' '+''.join((a[1] if a[0]==0 else a[1].lower()) for a,_ in gs[i]) for i in range(L)))
print({h:len(op[h][2]) for h in op})
