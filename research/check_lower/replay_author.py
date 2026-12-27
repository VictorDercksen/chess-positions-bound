import rules_own as RU,glob
from replay_pred import inV0,sq
for f in sorted(glob.glob('../lower/games_v0_*.txt')):
    n=bad=0;nv=0;S=set()
    for l in open(f):
        if ';' not in l:continue
        fen,mv=l.split(';',1);t=RU.fen(fen);p=RU.initial();ok=True
        for m in mv.split():
            p2=RU.legal(p,sq(m[:2]),sq(m[2:4]),m[4].upper() if len(m)>4 else None)
            if p2 is None:ok=False;break
            p=p2
        ok=ok and p.b==t.b and p.t==t.t and p.cr==(False,)*4 and p.ep is None
        b=''.join('.' if x is None else(x[1] if x[0]==0 else x[1].lower()) for x in t.b)
        n+=1;bad+=not ok;nv+=inV0(b);S.add(fen)
    print(f,'games',n,'failed replay',bad,'in V0',nv,'distinct',len(S))
