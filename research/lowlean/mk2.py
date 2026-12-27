# mk2.py config eps files cap tries: certificate (cert2), opening and main theorem for the node graph
import sys, os, re, math, subprocess, glob
import gen, prol2 as prol
D='/home/claude/wt-low/ChessBound/'
line=max(open(sys.argv[1]),key=lambda l:float(l.split()[0])); c=gen.parse(line)
r=prol.find(c,int(sys.argv[5])); assert r; ms=r[0]
for f in glob.glob(D+'LowG[0-9]*.lean'): os.remove(f)
SEG=20
def nenc(b,t): return sum((CD[k]+6*a)<<(4*s) for s,(a,k) in b.items())+(t<<256)
CD={4:1,0:2,1:3,2:4,3:5,5:6}
def game(ms):
    o='import ChessBound.LowGame\n\n/-! A game of %d plies from the initial position to the first position of the family. The last\nsegment is a loop that changes the parity. -/\n\nnamespace Chess.Low\n'%len(ms)
    b=prol.initial(); t=0; cas=15; ep=0; prev=None
    for i in list(range(0,NF,SEG))+[NF]:
        seg=ms[i:min(i+SEG,NF)] if i<NF else ms[NF:]
        for x,y,p in seg:
            a,k=b.pop(x); b[y]=(a,k if p is None else p)
            for z,m in ((4,3),(7,1),(0,2),(60,12),(63,4),(56,8)):
                if z in (x,y): cas&=~m
            ep=0
            if k==gen.P and abs(x-y)==16 and any(b.get(y+d)==(1-a,gen.P) and (y+d)//8==y//8 for d in (1,-1)): ep=(x+y)//2+1
            t^=1
        n=nenc(b,t)+(cas<<257)+(ep<<261); j=(i+SEG-1)//SEG
        txt=['⟨%d, %d, %s⟩'%(x,y,'none' if p is None else 'some .'+gen.KN[p]) for x,y,p in seg]
        o+='\n/-- The position after %d plies. -/\ndef pos%d : Nat :=\n  %d\n'%(i+len(seg),j,n)
        o+='\ntheorem reach%d : Reachable (dec pos%d) := play_next %s (l := [\n  %s])\n  (by decide +kernel)\n'%(j,j,'reach%d'%(j-1) if j else 'reach_initial',',\n  '.join(', '.join(txt[q:q+5]) for q in range(0,len(txt),5)))
    return o+'\nend Chess.Low\n', j
# second game: a black man goes round a triangle, the white rook moves three times
def second(ms,c):
    b=prol.initial(); t=0
    for x,y,p in ms:
        a,k=b.pop(x); b[y]=(a,k if p is None else p); t^=1
    tw=list(c['tw']); tb=list(c['tb']); ex=[]
    def go(x,y): nonlocal t; a=b.pop(x); assert y not in b and a[0]==t; b[y]=a; t^=1; ex.append((x,y,None)); assert prol.calm(b)
    def tog(sq): x=[z for z in sq if z in b][0]; go(x,[z for z in sq if z!=x][0])
    while t!=0 or tb[0] not in b: tog(tw if t==0 else tb)   # white to move, black rook on its first square
    if tw[0] not in b: tw.reverse()
    first=list(ex); ex=[]
    for x0,(a,k) in sorted(b.items()):
        if a!=1 or k in (gen.P,prol.K) or x0 in tb: continue
        bad=set(tw)
        for y in prol.quiet(b,x0):
            if y in bad: continue
            b2=dict(b); b2[y]=b2.pop(x0)
            for z in prol.quiet(b2,y):
                b3=dict(b2); b3[z]=b3.pop(y)
                if z in bad or z==x0 or x0 not in prol.quiet(b3,z): continue
                if not(prol.calm(b2) and prol.calm(b3)): continue
                for q in ((x0,y),(y,z),(z,x0)): tog(tw); go(*q)
                assert tw[1] in b and tb[0] in b and t==0
                return first,ex,tw,tb
    assert False
first,ex,tw,tb=second(ms,c); print('extra plies',len(first),len(ex)); c['tw'],c['tb']=tw,tb
NF=len(ms)+len(first); ms=ms+first+ex
# the order of the tempo squares is fixed by the opening: write it into the configuration for cert2
w=line.split(); w[2],w[3]=str(tw[0]),str(tw[1]); w[5],w[6]=str(tb[0]),str(tb[1])
open('/tmp/mk2_conf.txt','w').write(' '.join(w)+'\n')
out=subprocess.run(['nice','-n','10','./cert3','/tmp/mk2_conf.txt',sys.argv[2],D,sys.argv[3],sys.argv[4]],capture_output=True,text=True).stdout; print(out)
M=int(re.search(r'value \S+ = (\d+)',out).group(1)); G=re.search(r'last (\S+)',out).group(1)
txt,last=game(ms)
open(D+'LowOpening.lean','w').write(txt)
e=int(math.floor(math.log10(M)))
open(D+'LowMain.lean','w').write('''import ChessBound.%s
import ChessBound.LowOpening

/-!
# A lower bound for the number of reachable positions

At least %d positions can be reached, for the same `Reachable` as in the
upper bound. In the family no castling right and no en passant target is left.
-/

namespace Chess

open Low in
theorem reachable_card_lower : ∃ g : Fin %d →
    {p : Position // Reachable p}, Function.Injective g :=
  lower_bound (K := K0) (U := 2 ^ 24 - 1) T_ok r0 reach%d reach%d (by decide +kernel) (by decide)

theorem lower_gt : 10 ^ %d < %d := by decide

end Chess
'''%(G,M,M,last-1,last,e,M))
