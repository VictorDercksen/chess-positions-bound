# mk3.py config eps files cap tries: certificate (cert3), four openings and the main theorem
import sys, os, re, math, subprocess, glob
import gen, prol3 as prol
D='/home/claude/wt-low/ChessBound/'
line=max(open(sys.argv[1]),key=lambda l:float(l.split()[0])); c=gen.parse(line)
SEG=20
CD={4:1,0:2,1:3,2:4,3:5,5:6}
def nenc(b,t): return sum((CD[k]+6*a)<<(4*s) for s,(a,k) in b.items())+(t<<256)
def second(ms,w,c1):
    """end of the opening and a loop that changes the parity; c1 = colour of the image of White"""
    b=prol.initial(); t=0
    for x,y,p in ms:
        a,k=b.pop(x); b[y]=(a,k if p is None else p); t^=1
    A,B=(w['tw'],w['tb']) if c1==0 else (w['tb'],w['tw']); ex=[]
    def go(x,y): nonlocal t; a=b.pop(x); assert y not in b and a[0]==t; b[y]=a; t^=1; ex.append((x,y,None)); assert prol.calm(b)
    def tog(q): x=[z for z in q if z in b][0]; go(x,[z for z in q if z!=x][0])
    while t!=c1 or B[0] not in b: tog(A if t==c1 else B)
    first=list(ex); ex=[]; i0=0 if A[0] in b else 1
    for x0,(a,k) in sorted(b.items()):
        if a==c1 or k in (gen.P,prol.K) or x0 in B: continue
        bad=set(A)
        for y in prol.quiet(b,x0):
            if y in bad: continue
            b2=dict(b); b2[y]=b2.pop(x0)
            for z in prol.quiet(b2,y):
                b3=dict(b2); b3[z]=b3.pop(y)
                if z in bad or z==x0 or x0 not in prol.quiet(b3,z): continue
                if not(prol.calm(b2) and prol.calm(b3)): continue
                for q in ((x0,y),(y,z),(z,x0)): tog(A); go(*q)
                assert A[1-i0] in b and B[0] in b and t==c1
                return first,ex,i0
    raise Exception('no triangle')
def game(ms,NF,h):
    o='import ChessBound.LowGame\n\n/-! A game of %d plies from the initial position to an image of the first position of the\nfamily. The last segment is a loop that changes the parity. -/\n\nset_option Elab.async false\n\nnamespace Chess.Low\n'%len(ms)
    b=prol.initial(); t=0; cas=15; ep=0; j=-1
    for i in list(range(0,NF,SEG))+[NF]:
        seg=ms[i:min(i+SEG,NF)] if i<NF else ms[NF:]; j+=1
        for x,y,p in seg:
            a,k=b.pop(x); b[y]=(a,k if p is None else p)
            for z,m in ((4,3),(7,1),(0,2),(60,12),(63,4),(56,8)):
                if z in (x,y): cas&=~m
            ep=0
            if k==gen.P and abs(x-y)==16 and any(b.get(y+d)==(1-a,gen.P) and (y+d)//8==y//8 for d in (1,-1)): ep=(x+y)//2+1
            t^=1
        n=nenc(b,t)+(cas<<257)+(ep<<261)
        txt=['⟨%d, %d, %s⟩'%(x,y,'none' if p is None else 'some .'+gen.KN[p]) for x,y,p in seg]
        o+='\n/-- The position after %d plies. -/\ndef pos%s%d : Nat :=\n  %d\n'%(min(i+SEG,NF) if i<NF else len(ms),h,j,n)
        o+='\ntheorem reach%s%d : Reachable (dec pos%s%d) := play_next %s (l := [\n  %s])\n  (by decide +kernel)\n'%(h,j,h,j,'reach%s%d'%(h,j-1) if j else 'reach_initial',',\n  '.join(', '.join(txt[q:q+5]) for q in range(0,len(txt),5)))
    return o+'\nend Chess.Low\n', j
for f in glob.glob(D+'LowG[0-9]*.lean')+glob.glob(D+'LowOpen*.lean'): os.remove(f)
cases=[]
for h,(f,r) in zip('ABCD',((0,0),(0,1),(1,0),(1,1))):
    w=prol.image(c,f,r); g=prol.find(w,int(sys.argv[5])); assert g; ms=g[0]
    first,ex,i0=second(ms,w,r); NF=len(ms)+len(first); txt,last=game(ms+first+ex,NF,h)
    open(D+'LowOpen%s.lean'%h,'w').write(txt); a,b=last-1,last
    if i0: a,b=b,a
    cases.append('  · exact ⟨pos%s%d, pos%s%d, by decide +kernel, reach%s%d, reach%s%d⟩'%(h,a,h,b,h,a,h,b))
out=subprocess.run(['nice','-n','10','./cert3',sys.argv[1],sys.argv[2],D,sys.argv[3],sys.argv[4]],capture_output=True,text=True).stdout; print(out)
M=int(re.search(r'value \S+ = (\d+)',out).group(1)); G=re.search(r'last (\S+)',out).group(1)
open(D+'LowOpening.lean','w').write('''import ChessBound.LowData
import ChessBound.LowOpenA
import ChessBound.LowOpenB
import ChessBound.LowOpenC
import ChessBound.LowOpenD

/-! The four images of the first position are reachable, with both parities. -/

namespace Chess.Low

theorem images_ok : ∀ g : Sym, ∃ n n', imageOK T K0 (2 ^ 24 - 1) g n n' = true ∧
    Reachable (dec n) ∧ Reachable (dec n') := by
  rintro ⟨f, r⟩
  cases f <;> cases r
%s

end Chess.Low
'''%'\n'.join(cases))
N=4*M; e=int(math.floor(math.log10(N)))
open(D+'LowMain.lean','w').write('''import ChessBound.%s
import ChessBound.LowOpening

/-!
# A lower bound for the number of reachable positions

At least %d positions can be reached, for the same `Reachable`
as in the upper bound. In the family no castling right and no en passant target is left.
-/

namespace Chess

open Low in
theorem reachable_card_lower : ∃ g : Fin %d →
    {p : Position // Reachable p}, Function.Injective g :=
  lower_bound (K := K0) (U := 2 ^ 24 - 1) (M := %d) T_ok r0
    (by decide +kernel) images_ok (by decide)

theorem lower_gt : 10 ^ %d < %d := by decide

end Chess
'''%(G,N,N,M,e,N))
print('total',N,'%.4e'%N)
