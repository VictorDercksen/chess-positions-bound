import sys,time
sys.path.insert(0,'/home/claude/r3/tracks/check_lower')
from rules_own import *
def sq(s):return (ord(s[0])-97)+8*(int(s[1])-1)
def fen(b):
    r=[]
    for y in range(7,-1,-1):
        o='';e=0
        for x in range(8):
            m=b[y*8+x]
            if m is None:e+=1;continue
            if e:o+=str(e);e=0
            o+=m[1] if m[0]==0 else m[1].lower()
        if e:o+=str(e)
        r.append(o)
    return '/'.join(r)
ok=0;L=[];seen=set();out=open('gm.txt','w')
for l in open(sys.argv[1]):
    a,b=l.split(' ; ') if ' ; ' in l else l.split(';');t=a.split();p=initial();n=0
    for m in b.split():
        q=legal(p,sq(m[:2]),sq(m[2:4]),m[4] if len(m)>4 else None);assert q is not None,(l[:80],n,m);p=q if isinstance(q,Pos) else q[0];n+=1
    assert fen(p.b)==t[0] and p.t==(0 if t[1]=='w' else 1) and p.ep is None and not any(p.cr),(fen(p.b),t)
    ok+=1;L.append(n);seen.add((t[0],t[1]));out.write(t[0]+' '+t[1]+'\n')
print('games legal, end position equal to the target:',ok,'different targets',len(seen),'plies',min(L),max(L))
