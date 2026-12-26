from v0test import *
F=[l.split()[1:5] for l in open('v0test.log') if l.startswith('FAIL')];n=0
for f in F:
    tb,turn,_,_=R.from_fen(' '.join(f))
    for sd in range(100,108):
        try: g=solve(tb,turn,random.Random(sd))
        except Stuck as e: continue
        p=R.INIT
        for m in g.mv: assert R.is_legal(p,m);p=R.apply(p,m)
        assert p==(tb,turn,frozenset(),None);n+=1;open('games_v0_11.txt','a').write(R.fen(p)+' ; '+' '.join(nm(a)+nm(b)+(x or '') for a,b,x in g.mv)+'\n');print('solved with seed',sd,flush=True);break
    else: print('open',' '.join(f),flush=True)
print(n,'of',len(F))
