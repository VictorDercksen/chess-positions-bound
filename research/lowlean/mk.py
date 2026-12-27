# mk.py N files...: best configuration -> LowData.lean, LowOpening.lean, LowMain.lean (N = tries for the game)
import sys, os, json, math
import gen, prol
D='/home/claude/wt-low/ChessBound/'
lines=[l for f in sys.argv[2:] for l in open(f)]; line=max(lines,key=lambda l:float(l.split()[0])); c=gen.parse(line)
S,Z,ents,V=gen.build(c); M=V[0]; print('count',M,'%.3e'%M,'states',Z)
open(D+'LowData.lean','w').write('import ChessBound.LowCert\n\n/-! Data of the decision graph, made by a search program; everything is checked in the kernel. -/\n\nnamespace Chess.Low\n\n'+gen.lean(c,S,Z,ents,V,'')+'\n\nend Chess.Low\n')
r=prol.find(c,int(sys.argv[1])); assert r; ms=r[0]
SEG=20
def nenc(b,t): return sum((CD[k]+6*a)<<(4*s) for s,(a,k) in b.items())+(t<<256)
CD={4:1,0:2,1:3,2:4,3:5,5:6}
def game(ms):
    o='import ChessBound.LowGame\n\n/-! A game of %d plies from the initial position to the first position of the family. -/\n\nnamespace Chess.Low\n'%len(ms)
    b=prol.initial(); t=0; cas=15; ep=0; prev=None
    for i in range(0,len(ms),SEG):
        seg=ms[i:i+SEG]
        for x,y,p in seg:
            a,k=b.pop(x); b[y]=(a,k if p is None else p)
            for z,m in ((4,3),(7,1),(0,2),(60,12),(63,4),(56,8)):
                if z in (x,y): cas&=~m
            ep=0
            if k==gen.P and abs(x-y)==16 and any(b.get(y+d)==(1-a,gen.P) and (y+d)//8==y//8 for d in (1,-1)): ep=(x+y)//2+1
            t^=1
        n=nenc(b,t)+(cas<<257)+(ep<<261); j=i//SEG
        txt=['⟨%d, %d, %s⟩'%(x,y,'none' if p is None else 'some .'+gen.KN[p]) for x,y,p in seg]
        o+='\n/-- The position after %d plies. -/\ndef pos%d : Nat :=\n  %d\n'%(i+len(seg),j,n)
        o+='\ntheorem reach%d : Reachable (dec pos%d) := play_next %s (l := [\n  %s])\n  (by decide +kernel)\n'%(j,j,'reach%d'%(j-1) if j else 'reach_initial',',\n  '.join(', '.join(txt[q:q+5]) for q in range(0,len(txt),5)))
    return o+'\nend Chess.Low\n', j
txt,last=game(ms)
open(D+'LowOpening.lean','w').write(txt)
e=int(math.floor(math.log10(M)))
open(D+'LowMain.lean','w').write('''import ChessBound.LowData
import ChessBound.LowOpening

/-!
# A lower bound for the number of reachable positions

At least %s positions can be reached, for the same `Reachable` as in the
upper bound. In the family no castling right and no en passant target is left.
-/

namespace Chess

namespace Low

theorem cert_ok : certOK T S L = true := by decide +kernel

theorem count_ok : (%d ≤ rd (count Q S L) 0 ∧ 0 < Q) := by
  decide +kernel

end Low

open Low in
theorem reachable_card_lower : ∃ g : Fin %d →
    {p : Position // Reachable p}, Function.Injective g :=
  lower_bound (by decide +kernel) (by decide +kernel) (by decide +kernel) cert_ok (n := pos%d) reach%d
    (by decide +kernel) count_ok

theorem lower_gt : 10 ^ %d < %d := by decide

end Chess
'''%(M,M,M,last,last,e,M))
