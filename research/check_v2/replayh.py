import sys
sys.path.insert(0,'/home/claude/r3/tracks/check_lower');sys.dont_write_bytecode=True
import rules_own as RU
S=lambda x:'abcdefgh'.index(x[0])+8*(int(x[1])-1);n=0;L=[];pl=[]
T={l.strip() for l in open('hard_in.txt')}
for l in open('gwork/games_v2_77.txt'):
    f,mv=l.split(' ; ');p=RU.initial();mv=mv.split()
    for m in mv:
        q=RU.legal(p,S(m[:2]),S(m[2:4]),m[4].upper() if len(m)>4 else None);assert q is not None;p=q
    b=[None]*64
    for i,r in enumerate(f.split()[0].split('/')):
        x=0
        for ch in r:
            if ch.isdigit():x+=int(ch)
            else:b[8*(7-i)+x]=(0 if ch.isupper() else 1,ch.upper());x+=1
    assert list(p.b)==b and 'wb'[p.t]==f.split()[1] and not any(p.cr) and p.ep is None
    assert ' '.join(f.split()[:4]) in {' '.join(t.split()[:4]) for t in T};n+=1;L.append(f);pl.append(len(mv))
print('replayed',n,'distinct',len(set(L)),'plies',min(pl),max(pl))
