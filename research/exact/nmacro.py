# Number of 8x8 macrostates (pawn placement, material with bishop colours) allowed by BoardInv, and how the
# positions are spread over them. Castling rights and ep ignored (they add little).
from itertools import product
from collections import Counter
from math import comb,factorial,log10
from fractions import Fraction
F=[factorial(i) for i in range(70)]
def face(col):
    w=m=0
    for x in col:
        if x==1:w+=1
        elif x==2 and w:w-=1;m+=1
    return m
fc=Counter()
for col in product((0,1,2),repeat=6):fc[(col.count(1),col.count(2),face(col))]+=1
tot=Counter({(0,0,0):1})
for _ in range(8):
    n=Counter()
    for (a,b,f),x in tot.items():
        for (c,d,g),y in fc.items():
            if a+c<=8 and b+d<=8:n[(a+c,b+d,f+g)]+=x*y
    tot=n
print('pawn placements %.4g'%sum(tot.values()))
side=Counter() # (men, excess, denominators) -> number
for N in range(11):
  for LB in range(10):
    for DB in range(10):
      for R in range(11):
        for Q in range(10):
          ex=max(N-2,0)+max(LB-1,0)+max(DB-1,0)+max(R-2,0)+max(Q-1,0)
          if ex<=8:side[(N+LB+DB+R+Q,ex,F[N]*F[LB]*F[DB]*F[R]*F[Q]*2**(LB+DB))]+=1
print('side materials',sum(side.values()),'classes',len(side))
S=list(side.items())
# combine: total number and weight histogram
hw=Counter();hist=Counter();cnt=0;W=0.0;PW=Counter();MEN=Counter()
byn={}
for (n,ex,d),c in S:byn.setdefault((n,ex),[]).append((d,c))
for (w,b,f),x in tot.items():
    for (n1,e1),L1 in byn.items():
        if w+e1>8:continue
        for (n2,e2),L2 in byn.items():
            if b+e2>8:continue
            men=2+w+b+n1+n2
            if men+w+e1+b+e2>40+f:continue
            free=64-w-b
            base=2*F[free]//F[free-2-n1-n2]
            for d1,c1 in L1:
                for d2,c2 in L2:
                    p=base/(d1*d2);k=x*c1*c2;cnt+=k;W+=k*p;PW[w+b]+=k*p;MEN[men]+=k*p;v=round(log10(p),1);hist[v]+=k;hw[v]+=k*p
print('macrostates satisfying BoardInv: %.4g  positions (no king safety) %.4g'%(cnt,W))
cum=0;cn=0
marks=[.5,.9,.99,.999,.9999,.99999]
for v in sorted(hist,reverse=True):
    cum+=hw[v];cn+=hist[v]
    while marks and cum>=marks[0]*W:print('fraction %.4f of positions lies in the %.3g largest macrostates (size down to 1e%.1f)'%(marks.pop(0),cn,v))
print('largest macrostate 1e%.1f'%max(hist))

print('pawns: share of positions',{a:round(PW[a]/W,3) for a in sorted(PW) if PW[a]/W>.002},'mean %.2f'%(sum(a*x for a,x in PW.items())/W))
print('mean men %.2f'%(sum(a*x for a,x in MEN.items())/W))
