import sys,rules as R
"""replay of game files with the generator of rules.py; prints number of verified games, distinct targets"""
S=set();n=0;pl=[]
for f in sys.argv[1:]:
    for l in open(f):
        fen,mv=l.split(' ; ');p=R.INIT
        for m in mv.split():
            a=ord(m[0])-97+8*(int(m[1])-1);b=ord(m[2])-97+8*(int(m[3])-1);x=(a,b,m[4] if len(m)>4 else None);assert R.is_legal(p,x),(fen,m);p=R.apply(p,x)
        assert R.fen(p)==fen,(R.fen(p),fen);S.add(fen);n+=1;pl.append(len(mv.split()))
print(n,len(S),min(pl),max(pl))
