# writes data.txt from the Lean files: wdP digits, cTE, cTI (n a b f), fT6, mT6
import re,sys
R='/home/claude/wt-r6t/ChessBound/'
s=open(R+'R5TableData.lean').read()
i=s.index('def wdP'); wd=[int(x,16) for x in re.findall(r'0x[0-9a-f]+',s[i:])]
assert len(wd)==16
o=open('data.txt','w')
for F in range(16):
    for k in range(225):
        o.write(' '.join(str(wd[F]>>(32*(9*k+e))&0xffffffff) for e in range(9))+'\n')
c=open(R+'R6Const.lean').read()
def lit(name):
    m=re.search(r'def '+name+r' :[^\n]*:=\n(.*?)(?=\n\n)',c,re.S); return eval(re.sub(r'cT[EI]\d+',lambda q:'0',m.group(1)) if name in('cTE','cTI') else m.group(1))
for M in 'EI':
    for n in range(27):
        t=lit(f'cT{M}{n}'); assert len(t)==9
        for a in range(9):
            assert len(t[a])==9
            for b in range(9):
                assert len(t[a][b])==min(a,b)+1
                o.write(' '.join(map(str,t[a][b]+[0]*(9-len(t[a][b]))))+'\n')
for nm in('fT6','mT6'):
    t=lit(nm); assert len(t)==3
    for g in t:
        assert len(g)==6
        for r in g:
            assert len(r)==27; o.write(' '.join(map(str,r))+'\n')
