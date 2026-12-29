# mk8.py : modules of stage B: S2 with its own table (machines F2, J2) and with the lines on the file and the rank of D's king; prints them in order
import os
O='/home/claude/wt-r6e/ChessBound/'
H='set_option maxRecDepth 100000\nset_option Elab.async false\n'
def ktyp(f,r):
    x,y=min(f,7-f),min(r,7-r);a,b=min(x,y),max(x,y)
    return (0 if b==0 else 1 if b==1 else 2) if a==0 else (3 if b==1 else 4) if a==1 else 5
grp=lambda f,r:[0,1,1,2,2,2][ktyp(f,r)]
mv=lambda t:'F2' if t<3 else 'J2'
mt=lambda t:'Et' if t<3 else 'It'
def w(n,imp,doc,body):
    t=''.join(f'import ChessBound.{i}\n' for i in imp)+f'/-! {doc} (generated, checked by the kernel). -/\n'+H+body
    p=O+n+'.lean'
    if not os.path.exists(p) or open(p).read()!=t: open(p,'w').write(t)
    print(n)
for X in ('F2','J2'):
    p='R8C'+X; tag=f'r8c_tag "{X}"\n'
    w('R8Bt'+X,['R8CGen'],f'Machine {X}: tables',tag+'r8c_mach\n')
    w(p+'Num',['R8Bt'+X]+[f'R5Tab{d}' for d in range(2,8)],f'Certificate of machine {X}: values at the end and sizes',tag+'r8c_base\n')
    w(p+'L',[p+'Num'],f'Certificate of machine {X}: steps of the machine, comparison',tag+'r8c_stl\nr8c_ck\n')
    for d in range(7,1,-1): w(p+f'U{d}',[p+'Num'],f'Certificate of machine {X}: exact pawn states, file {d}',tag+f'r8c_stu {d}\n')
    for c in range(3): w(p+f'T{c}',[p+'L',p+'U6',p+'U7'],f'Certificate of machine {X}: files 6 and 7, class {c}',tag+f'r8c_top6 {c}\n')
    bl=[]
    for c in range(3):
        for t in range(10):
            if c==1 and t in(7,8,9): continue
            bl.append(p+f'B{c}{t}')
            w(bl[-1],[p+f'T{c}']+[p+f'U{d}' for d in range(2,6)],f'Certificate of machine {X}: blocks, class {c}, type {t} on file 5',tag+f'r8c_blk {c} {t} 1200\n')
    w(p+'All',['R5Tab0','R5Tab1']+bl,f'Certificate of machine {X}: all blocks, the relation before file 0',tag+'r8c_all\n')
    w('R8Num'+X,['R7Gen','R8Bt'+X],f'Machine {X}: steps written out',f'run_cmd do for k in List.range 8 do Chess.R7.Gen.addTab7 "{X}" (7 - k)\n')
for g in range(3):
    for t in range(6): w(f'R8Top{g}{t}',['R8Gen','R8Bt'+mv(t),'R7Bt'+mt(t)],f"Values at the end for two checkers, group {g} of the squares of M's king, type {t} of D's king",f'r8_top {g} {t}\n')
kd=[(f,r) for f in range(4) for r in range(8)]
for f,r in kd: w(f'R8Au{f}{r}',['R8Gen'],f"Automaton of the patterns with lines, D's king on {f}{r}",f'r8_au {f} {r}\n')
adj=lambda F,R,f,r:abs(F-f)<=1 and abs(R-r)<=1
for F in range(8):
    for R in range(8):
        ms=[]
        for t in range(6):
            k=[x for x in kd if ktyp(*x)==t and not adj(F,R,*x)]
            if k: ms.append(f'R8P{F}{R}t{t}'); w(f'R8P{F}{R}t{t}',['R8Gen','R8Num'+mv(t),'R7Num'+mt(t),f'R8Top{grp(F,R)}{t}']+[f'R8Au{a}{b}' for a,b in k]+[f'R7Au{a}{b}' for a,b in k],f"M's king on {F}{R}, D's king of type {t}, two checkers, lines",f'r8_s2 {F} {R} '+' '.join(str(8*a+b) for a,b in k)+'\n')
        w(f'R8Sq{F}{R}',['R8Asm',f'R7S{F}{R}E',f'R7S{F}{R}I']+ms,f"M's king on {F}{R}: all squares of D's king",f'r8_sq {F} {R}\n')
w('R8All',['R8Asm']+[f'R8Sq{F}{R}' for F in range(8) for R in range(8)],'Two checkers with the own table: all pairs of kings','r8_all\n')
w('R8Final',['R8All','E7All','R7Cas'],'The count of stage B from the tables and the certificates','r8_count\n')
