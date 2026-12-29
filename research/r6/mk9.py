# mk9.py : modules of stage C without the certificates (mk9c.py): pawn runs (machines It, Es), main runs (machines E3, I3), assembly; prints them in order
import os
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
TS={'E':(0,1,2),'I':(3,4,5)}; XP={'E':'Es','I':'It'}
adj=lambda F,R,a,b: abs(F-a)<=1 and abs(R-b)<=1
def fM(F,R,d): return abs(d-F)==1 and R<6
def fD(F,R,a,b,d): return abs(d-a)==1 and b>=2 and not fM(F,R,d)
for z,X in XP.items():
    w(f'R9Bt{X}z',['R9Gen','R7Bt'+X],f'Machine {X} without the types of three to six pawns: tables',f'r9_z "{X}"\n')
    w(f'R9Num{X}z',['R7Gen',f'R9Bt{X}z'],f'Machine {X}z: steps written out',f'run_cmd do for k in List.range 8 do Chess.R7.Gen.addTab7 "{X}z" (7 - k)\n')
    for g in range(3):
        for t in TS[z]:
            w(f'R9PTop{g}{t}',['R9Gen','R7Bt'+X],f"Values at the end of the pawn runs, group {g} of the squares of M's king, type {t} of D's king",f'r9_ptop {g} {t}\n')
            w(f'R9Top{g}{t}',['R9Gen',f'R9Bt{z}3'],f"Values at the end of the main runs, group {g} of the squares of M's king, type {t} of D's king",f'r9_top "{z}3" {g} {t}\n')
q=[]
for F in range(8):
    for R in range(8):
        g=grp(F,R); m=[]; p=[]
        for z,X in XP.items():
            ts=[t for t in TS[z] if any(ktyp(a,b)==t and not adj(F,R,a,b) for a in range(4) for b in range(8))]
            tp=[t for t in ts if any(ktyp(a,b)==t and not adj(F,R,a,b) and b>=3 and any(fD(F,R,a,b,d) for d in (a-1,a+1)) for a in range(4) for b in range(8))]
            if tp:
                n=f'R9Q{F}{R}{z}'; p.append(n)
                w(n,['R9Gen','R7Num'+X,f'R9Num{X}z']+[f'R9PTop{g}{t}' for t in tp],f"Pawn runs, M's king on {F}{R}, D's king of the types {tuple(tp)}",f'r9_p1 {F} {R} '+' '.join(map(str,tp))+'\n')
            n=f'R9S{F}{R}{z}'; m.append(n)
            w(n,['R9Gen',f'R9Num{z}3',f'R9Num{z}3f',f'R7S{F}{R}{z}']+[f'R9Top{g}{t}' for t in ts],f"Main runs of stage C, M's king on {F}{R}, D's king of the types {tuple(ts)}",f'r9_s1 {F} {R} '+' '.join(map(str,ts))+'\n')
        w(f'R9Sq{F}{R}',['R9Hyp']+m+p+[f'R8P{F}{R}t{t}' for t in range(6)],f"Stage C: M's king on {F}{R}, all squares of D's king",f'r9_sq {F} {R}\n')
w('R9All',['R9Hyp']+[f'R9Sq{F}{R}' for F in range(8) for R in range(8)],'Stage C: all pairs of kings','r9_all\n')
w('R9Final',['R9All','E7All','R7Cas'],'The count of stage C from the tables and the certificates','r9_count\n')
