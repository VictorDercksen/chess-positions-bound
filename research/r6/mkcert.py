# mkcert.py X... : modules of the certificate of machine X (ChessBound/R7C<X>*.lean); prints their order
import sys
O='/home/claude/wt-r6/ChessBound/'
H='set_option maxRecDepth 100000\nset_option Elab.async false\n'
def w(n,imp,doc,body):
    open(O+n+'.lean','w').write(''.join(f'import ChessBound.{i}\n' for i in imp)+f'/-! {doc} (generated, checked by the kernel). -/\n'+H+body); print(n)
for X in sys.argv[1:]:
    p='R7C'+X; tag=f'r7c_tag "{X}"\n'
    w('R7Bt'+X,['R7CGen'],f'Machine {X}: tables',tag+'r7c_mach\n')
    w('R7Num'+X,['R7Gen','R7Bt'+X],f'Machine {X}: steps written out',f'run_cmd do for k in List.range 8 do Chess.R7.Gen.addTab7 "{X}" (7 - k)\n')
    w(p+'Num',['R7Bt'+X]+[f'R5Tab{d}' for d in range(2,8)],f'Certificate of machine {X}: values at the end and sizes',tag+'r7c_base\n')
    w(p+'L',[p+'Num'],f'Certificate of machine {X}: steps of the machine, comparison',tag+'r7c_stl\nr7c_ck\n')
    for d in range(7,1,-1): w(p+f'U{d}',[p+'Num'],f'Certificate of machine {X}: exact pawn states, file {d}',tag+f'r7c_stu {d}\n')
    for c in range(3): w(p+f'T{c}',[p+'L',p+'U6',p+'U7'],f'Certificate of machine {X}: files 6 and 7, class {c}',tag+f'r7c_top6 {c}\n')
    bl=[]
    for c in range(3):
        for t in range(10):
            if c==1 and t in(7,8,9): continue
            bl.append(p+f'B{c}{t}')
            w(bl[-1],[p+f'T{c}']+[p+f'U{d}' for d in range(2,6)],f'Certificate of machine {X}: blocks, class {c}, type {t} on file 5',tag+f'r7c_blk {c} {t} 1200\n')
    w(p+'All',['R5Tab0','R5Tab1']+bl,f'Certificate of machine {X}: all blocks, the relation before file 0',tag+'r7c_all\n')
