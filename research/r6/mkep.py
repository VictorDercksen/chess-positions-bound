# mkep.py : modules for the positions with an en passant target: certificates of the machines P (values) and Pt (surplus, old term), runs, assembly; prints them in order
import os,re
O='/home/claude/wt-r6e/ChessBound/'
H='set_option maxRecDepth 100000\nset_option Elab.async false\n'
def ktyp(f,r):
    x,y=min(f,7-f),min(r,7-r);a,b=min(x,y),max(x,y)
    return (0 if b==0 else 1 if b==1 else 2) if a==0 else (3 if b==1 else 4) if a==1 else 5
grp=lambda f,r:[0,1,1,2,2,2][ktyp(f,r)]
def w(n,imp,doc,body):
    t=''.join(f'import ChessBound.{i}\n' for i in imp)+f'/-! {doc} (generated, checked by the kernel). -/\n'+H+body
    p=O+n+'.lean'
    if not os.path.exists(p) or open(p).read()!=t: open(p,'w').write(t)
    print(n)
for d in range(8): w(f'E7Tab{d}',['E7TabGen',f'R5Tab{d}'],f'Rows of the exact pawn states for the letters of `acE`, file {d}',f'e7_tab {d}\n')
for X in ('P','Pt'):
    p='E7C'+X; tag=f'e7c_tag "{X}"\n'
    w('E7Bt'+X,['E7CGen'],f'Machine {X}: tables',tag+'e7c_mach\n')
    w(p+'Num',['E7Bt'+X]+[f'E7Tab{d}' for d in range(2,8)],f'Certificate of machine {X}: values at the end and sizes',tag+'e7c_base\n')
    w(p+'L',[p+'Num'],f'Certificate of machine {X}: steps of the machine, comparison',tag+'e7c_stl\ne7c_ck\n')
    for d in range(7,1,-1): w(p+f'U{d}',[p+'Num'],f'Certificate of machine {X}: exact pawn states, file {d}',tag+f'e7c_stu {d}\n')
    for c in range(4): w(p+f'T{c}',[p+'L',p+'U6',p+'U7'],f'Certificate of machine {X}: files 6 and 7, class {c}',tag+f'e7c_top6 {c}\n')
    bl=[]
    for c in range(4):
        for t in range(10):
            if c>1 and t>6: continue
            bl.append(p+f'B{c}{t}')
            w(bl[-1],[p+f'T{c}']+[p+f'U{d}' for d in range(2,6)],f'Certificate of machine {X}: blocks, class {c}, type {t} on file 5',tag+f'e7c_blk {c} {t} 1200\n')
    w(p+'All',['E7Tab0','E7Tab1']+bl,f'Certificate of machine {X}: all blocks, the relation before file 0',tag+'e7c_all\n')
    w('E7Num'+X,['R7Gen','E7Bt'+X],f'Machine {X}: steps written out',f'run_cmd do for k in List.range 8 do Chess.R7.Gen.addTab7 "{X}" (7 - k)\n')
for g in range(3):
    for t in range(6): w(f'E7Top{g}{t}',['E7Gen','E7BtP','E7BtPt'],f"Values at the end, group {g} of the squares of M's king, type {t} of D's king",f'e7_top {g} {t}\n')
TS=((0,1,3),(2,),(4,),(5,))
for F in range(8):
    for R in range(8):
        g=grp(F,R); ms=[]
        for i,ts in enumerate(TS):
            n=f'E7S{F}{R}{"abcd"[i]}'; ms.append(n)
            w(n,['E7Gen','E7NumP','E7NumPt']+[f'E7Top{g}{t}' for t in ts],f"En passant: M's king on {F}{R}, D's king of the types {ts}",f'e7_s {F} {R} '+' '.join(map(str,ts))+'\n')
        w(f'E7Sq{F}{R}',['E7Asm']+ms,f"En passant: M's king on {F}{R}, all squares of D's king",f'e7_sq {F} {R}\n')
w('E7All',['E7Asm']+[f'E7Sq{F}{R}' for F in range(8) for R in range(8)],'En passant: all pairs of kings','e7_final\n')
