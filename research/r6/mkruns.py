# mkruns.py : modules of the runs for D's king of type 3 to 5 (machine I, small machine Is); prints them in order
O='/home/claude/wt-r6/ChessBound/'
H='set_option maxRecDepth 100000\nset_option Elab.async false\n'
def ktyp(f,r):
    x,y=min(f,7-f),min(r,7-r);a,b=min(x,y),max(x,y)
    return (0 if b==0 else 1 if b==1 else 2) if a==0 else (3 if b==1 else 4) if a==1 else 5
grp=lambda f,r:[0,1,1,2,2,2][ktyp(f,r)]
def w(n,imp,doc,body):
    open(O+n+'.lean','w').write(''.join(f'import ChessBound.{i}\n' for i in imp)+f'/-! {doc} (generated, checked by the kernel). -/\n'+H+body)
    print(n)
T=[3,4,5]; kd=[(f,r) for f in range(4) for r in range(8) if ktyp(f,r) in T]
for g in range(3):
    for t in T:
        w(f'R7Top{g}{t}',['R7Gen','R7BtI'],f"Values at the end, group {g} of the squares of M's king, type {t} of D's king",f'run_cmd Chess.R7.Gen.addTop7 {g} {t}\n')
        w(f'R7Mop{g}{t}',['R7Gen','R7BtIs'],f"Values at the end for two checkers, group {g} of the squares of M's king, type {t} of D's king",f'run_cmd Chess.R7.Gen.addTop7 {g} {t} true\n')
for f,r in kd: w(f'R7Au{f}{r}',['R7RunGen'],f"Automaton of the patterns, D's king on {f}{r}",f'r7_au {f} {r}\n')
adj=lambda F,R,f,r:abs(F-f)<=1 and abs(R-r)<=1
for F in range(8):
    for R in range(8):
        g=grp(F,R)
        w(f'R7S{F}{R}',['R7RunGen','R7NumI']+[f'R7Top{g}{t}' for t in T],f"M's king on {F}{R}, at most one checker",f'r7_s1 {F} {R}\n')
        for t in T:
            k=[x for x in kd if ktyp(*x)==t and not adj(F,R,*x)]
            if k: w(f'R7P{F}{R}t{t}',['R7RunGen','R7NumIs',f'R7Mop{g}{t}']+[f'R7Au{a}{b}' for a,b in k],f"M's king on {F}{R}, D's king of type {t}, two checkers",f'r7_s2 {F} {R} '+' '.join(str(8*a+b) for a,b in k)+'\n')
