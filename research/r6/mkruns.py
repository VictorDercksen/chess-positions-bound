# mkruns.py : modules of the runs, all machines (E, I for the values, Es, Is for two checkers, bad shapes and castling); prints them in order
import os,glob
O='/home/claude/wt-r6/ChessBound/'
H='set_option maxRecDepth 100000\nset_option Elab.async false\n'
def ktyp(f,r):
    x,y=min(f,7-f),min(r,7-r);a,b=min(x,y),max(x,y)
    return (0 if b==0 else 1 if b==1 else 2) if a==0 else (3 if b==1 else 4) if a==1 else 5
grp=lambda f,r:[0,1,1,2,2,2][ktyp(f,r)]
mac=lambda t:'E' if t<3 else 'I'
map_=lambda t:'Es' if t<3 else 'It'
done=[]
def w(n,imp,doc,body):
    t=''.join(f'import ChessBound.{i}\n' for i in imp)+f'/-! {doc} (generated, checked by the kernel). -/\n'+H+body
    p=O+n+'.lean'
    if not os.path.exists(p) or open(p).read()!=t: open(p,'w').write(t)
    done.append(n); print(n)
for p in glob.glob(O+'R7S[0-9]*.lean')+glob.glob(O+'R7P[0-9]*.lean')+glob.glob(O+'R7C*Is*.lean')+glob.glob(O+'R7*Is.lean')+glob.glob(O+'R7RopIs*.lean'): os.remove(p)
kd=[(f,r) for f in range(4) for r in range(8)]
for X in ('E','I','Es','Et','It'): w('R7Num'+X,['R7Gen','R7Bt'+X],f'Machine {X}: steps written out',f'run_cmd do for k in List.range 8 do Chess.R7.Gen.addTab7 "{X}" (7 - k)\n')
for g in range(3):
    for t in range(6):
        d=f"group {g} of the squares of M's king, type {t} of D's king"
        w(f'R7Top{g}{t}',['R7Gen','R7Bt'+mac(t)],'Values at the end, '+d,f'run_cmd Chess.R7.Gen.addTop7 {g} {t}\n')
        w(f'R7Sop{g}{t}',['R7Gen','R7Bt'+mac(t)+'t'],'Values at the end for the bad shapes, '+d,f'run_cmd Chess.R7.Gen.addTopS {g} {t}\n')
        w(f'R7Mop{g}{t}',['R7Gen']+sorted({'R7Bt'+map_(t),'R7Bt'+mac(t)+'t'}),'Values at the end for two checkers, '+d,f'run_cmd Chess.R7.Gen.addTopM {g} {t}\n')
for X in ('Es','It'):
    for a in range(3):
        for b in range(3):
            if a+b: w(f'R7Rop{X}{a}{b}',['R7CasGen','R7Bt'+X],f"Values at the end for castling, machine {X}, {a} rooks of M and {b} rooks of D",f'r7_wtop "{X}" {a} {b}\n')
for f,r in kd: w(f'R7Au{f}{r}',['R7RunGen'],f"Automaton of the patterns, D's king on {f}{r}",f'r7_au {f} {r}\n')
adj=lambda F,R,f,r:abs(F-f)<=1 and abs(R-r)<=1
run=[]
for F in range(8):
    for R in range(8):
        g=grp(F,R); mods=[]
        for m,ts in (('E',(0,1,2)),('I',(3,4,5))):
            n=f'R7S{F}{R}{m}'; mods.append(n)
            w(n,['R7RunGen','R7Num'+m,'R7Num'+m+'t']+[f'R7{x}{g}{t}' for x in ('Top','Sop') for t in ts],f"M's king on {F}{R}, D's king of the types {ts}, at most one checker",f'r7_s1 {F} {R} '+' '.join(map(str,ts))+'\n')
        for t in range(6):
            k=[x for x in kd if ktyp(*x)==t and not adj(F,R,*x)]
            if k:
                n=f'R7P{F}{R}t{t}'; mods.append(n)
                w(n,['R7RunGen']+sorted({'R7Num'+map_(t),'R7Num'+mac(t)+'t'})+[f'R7Mop{g}{t}']+[f'R7Au{a}{b}' for a,b in k],f"M's king on {F}{R}, D's king of type {t}, two checkers",f'r7_s2 {F} {R} '+' '.join(str(8*a+b) for a,b in k)+'\n')
        w(f'R7Sq{F}{R}',['R7Hyp']+mods,f"M's king on {F}{R}: all squares of D's king",f'r7_sq {F} {R}\n')
nr=lambda i:(i&1)+(i>>1&1)
rk=lambda i,q:([(7,q)] if i&1 else [])+([(0,q)] if i&2 else [])
ks=lambda i,q:[(4,q)] if i else [(f,r) for f in range(8) for r in range(8)]
cas=[]
for i in range(4):
    for j in range(4):
        if i+j==0: continue
        m=rk(i,0)+rk(j,7)
        prs=[(p,q) for p in ks(i,0) for q in ks(j,7) if not adj(*p,*q) and p not in m and q not in m]
        for lo in range(0,len(prs),20):
            ts=sorted({map_(ktyp(*q)) for _,q in prs[lo:lo+20]})
            n=f'R7Ca{i}{j}'+(f'x{lo//20}' if len(prs)>20 else ''); cas.append(n)
            w(n,['R7CasGen']+[f'R7Num{X}' for X in ts]+[f'R7Rop{X}{nr(i)}{nr(j)}' for X in ts],f"Castling: rights {i} of M and {j} of D (1 king's side, 2 queen's side, 3 both)",f'r7_casw {i} {j} {lo} 20\n')
w('R7Cas',['R7Hyp']+cas,'Castling: all cases','r7_casok\n')
w('R7Count',['R7Cas']+[f'R7Sq{F}{R}' for F in range(8) for R in range(8)],'The count from the tables and the certificates','r7_final\n')
