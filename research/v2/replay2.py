# replay with the referee's independent rules (rules_own.py)
import sys,rules_own as RU
sq=lambda x:'abcdefgh'.index(x[0])+8*(int(x[1])-1);n=0
for l in open(sys.argv[1]):
    f,mv=l.split(' ; ');p=RU.initial()
    for m in mv.split():
        q=RU.legal(p,sq(m[:2]),sq(m[2:4]),m[4].upper() if len(m)>4 else None);assert q is not None,(m,f);p=q
    b=[None]*64
    for i,r in enumerate(f.split()[0].split('/')):
        x=0
        for ch in r:
            if ch.isdigit(): x+=int(ch)
            else: b[8*(7-i)+x]=(0 if ch.isupper() else 1,ch.upper());x+=1
    assert list(p.b)==b and 'wb'[p.t]==f.split()[1] and not any(p.cr) and p.ep is None;n+=1
print('replayed with the second rules program:',n)
