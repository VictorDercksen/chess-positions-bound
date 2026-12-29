# Lean files for the boxes, White to move and the mirror image with Black to move
import sys
L=[l.split() for l in open('boxes.txt')]
def flip(m):
    r=[0]*64
    for s in range(64):
        x=m[s]; r[s^56]=(x&1)|((x>>6)&0x7e)|((x&0x7e)<<6)
    return r
hx=lambda m:'0x'+''.join('%04x'%m[s] for s in range(63,-1,-1))
E=[]
for a in L:
    s,t=int(a[1]),int(a[2]); m=[int(x,16) for x in a[3:]]
    E.append(('.white',s,t,56,hx(m))); E.append(('.black',s^56,t^56,0,hx(flip(m))))
W=[e for e in E if e[0]=='.white']; B=[e for e in E if e[0]=='.black']
P=[W[:464],W[464:],B[:464],B[464:]]
import os
os.makedirs('../../ChessSolve/Enclosed',exist_ok=True)
for i,p in enumerate(P):
    c=p[0][0]
    f=f'''import ChessSolve.BoxCheck

set_option maxRecDepth 100000

namespace Chess.Box

/-- Source and target of the mating knight, and the box. -/
def enc{i} : List (Sq × Sq × Nat) := [
  '''+',\n  '.join(f'({e[1]}, {e[2]}, {e[4]})' for e in p)+f''']

theorem enc{i}_ok : (enc{i}.all fun e =>
    win true {c} (.node e.1 e.2.1 none .knight (.knight e.2.1) []) e.2.2 {p[0][3]}) = true := by
  decide +kernel

end Chess.Box
'''
    open(f'../../ChessSolve/Enclosed/Part{i}.lean','w').write(f)
