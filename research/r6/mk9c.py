# mk9c.py X... : modules of the certificates of the machines with 13 types (stage C), and their steps written out; prints them in order
import os,sys
O='/home/claude/wt-r6e/ChessBound/'
H='set_option maxRecDepth 100000\nset_option Elab.async false\n'
def w(n,imp,doc,body):
    t=''.join(f'import ChessBound.{i}\n' for i in imp)+f'/-! {doc} (generated, checked by the kernel). -/\n'+H+body
    p=O+n+'.lean'
    if not os.path.exists(p) or open(p).read()!=t: open(p,'w').write(t)
    print(n)
# marks (0 none, 1 white, 2 black) on the files 6 and 7 of the classes
CL=((0,0),(0,1),(0,2),(1,0),(1,2),(2,0),(2,1))
kd=lambda t:0 if t<7 else 1 if t<10 else 2
def ok(c,t):
    # marks of one color stand on the files x-1, x+1
    for col in (1,2):
        fs=[f for f,m in ((5,kd(t)),(6,CL[c][0]),(7,CL[c][1])) if m==col]
        if not any(all(abs(f-x)==1 for f in fs) for x in range(8)): return False
    return True
for X in sys.argv[1:]:
    p='R9C'+X; tag=f'r9c_tag "{X}"\n'
    w('R7Bt'+X,['R9CGen'],f'Machine {X}: tables',tag+'r9c_mach\n')
    for z in ('','f'): w(f'R9Num{X}{z}',['R7Gen','R7Bt'+X],f'Machine {X}{z}: steps written out',f'run_cmd do for k in List.range 8 do Chess.R7.Gen.addTab7 "{X}{z}" (7 - k)\n')
    w(p+'Num',['R7Bt'+X]+[f'R9Tab{d}' for d in range(2,8)],f'Certificate of machine {X}: values at the end and sizes',tag+'r9c_base\n')
    w(p+'L',[p+'Num'],f'Certificate of machine {X}: steps of the machine, comparison',tag+'r9c_stl\nr9c_ck\n')
    for d in range(7,1,-1): w(p+f'U{d}',[p+'Num'],f'Certificate of machine {X}: exact pawn states, file {d}',tag+f'r9c_stu {d}\n')
    for c in range(7): w(p+f'T{c}',[p+'L',p+'U6',p+'U7'],f'Certificate of machine {X}: files 6 and 7, class {c}',tag+f'r9c_top6 {c}\n')
    bl=[]
    for c in range(7):
        for t in range(13):
            if not ok(c,t): continue
            bl.append(p+f'B{c}x{t:02}')
            w(bl[-1],[p+f'T{c}']+[p+f'U{d}' for d in range(2,6)],f'Certificate of machine {X}: blocks, class {c}, type {t} on file 5',tag+f'r9c_blk {c} {t} 1200\n')
    w(p+'All',['R9Tab0','R9Tab1']+bl,f'Certificate of machine {X}: all blocks, the relation before file 0',tag+'r9c_all\n')
