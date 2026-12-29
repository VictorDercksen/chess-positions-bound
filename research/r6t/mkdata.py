L=[list(map(int,l.split())) for l in open('cmgr.txt')]
# bO: exact counts instead of scaled ones
T=open('cmty.txt').read().split('\n'); bO=[list(map(int,l.split())) for l in T[2*225:3*225]]
tab={'cmA':L[0:225],'cmB':bO,'cmQ':L[450:675],'cmS':L[675:900]}
doc={'cmS':'at most one man attacking `D`\'s king, any colors on orthogonal squares','cmA':'no attacker, two marked men of a pattern of any type but `bO`, times `4000 / rT`, rounded up',
'cmB':'no attacker, two marked men of a pattern `bO`','cmQ':'no attacker, one marked man (rook or queen)'}
o=['''/-!
# Table of constants for typed squares: bounds for the letters of `M` (data)

Computed by `research/r6t` (dump.cpp, mkdata.py). NOT PROVED here, see `R6TabChkS`. Every list has an entry for each class vector `k` at `D`'s king:
digits in base `2^48`, digit `16 E + F` for `F` men of `M` without a class, at most `E` promoted men, marked men included.
-/

namespace Chess.R5.T.Typ
''']
for n in ('cmS','cmA','cmB','cmQ'):
    r=[]
    for row in tab[n]:
        assert max(row)<2**32
        r.append(hex(sum(x<<(48*i) for i,x in enumerate(row))))
    o.append(f'/-- {doc[n]}. -/\ndef {n} : List Nat := ['+',\n  '.join(r)+']\n')
o.append('end Chess.R5.T.Typ')
open('/home/claude/wt-r6t/ChessBound/R6TabData.lean','w').write('\n'.join(o)+'\n')
