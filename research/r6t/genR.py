R='/home/claude/wt-r6t/ChessBound/'
sz=lambda v:v//45+v//9%5+v%9
hd='''
namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

'''
doc={'S':'at most one checker','A':'two marked men, all types but `bO`','B':'two marked men, type `bO`','Q':'one marked man and a pawn'}
mu={'S':0,'A':2,'B':2,'Q':1}
mods=[]
for t in 'SABQ':
    ms=[(m,[v for v in range(225) if m+sz(v)+mu[t]<=26]) for m in range(27-mu[t])]
    grp=[];cur=[];n=0
    for m,vs in ms:
        if cur and n+len(vs)>460: grp.append(cur);cur=[];n=0
        cur.append((m,vs));n+=len(vs)
    grp.append(cur)
    for g,cu in enumerate(grp):
        o=[f'import ChessBound.R6TabCt\n/-! # Rows of the certificate for {doc[t]}, {cu[0][0]} to {cu[-1][0]} officers without a class at `D`\'s king (generated) -/'+hd]
        for m,vs in cu:
            ch=[vs[i:i+15] for i in range(0,len(vs),15)]
            for i,c in enumerate(ch): o.append(f'theorem r{t}{m}_{i} : chkL c{t} XL{m} {m} [{",".join(map(str,c))}] = true := by decide +kernel\n')
            L=' ++ ('.join('['+','.join(map(str,c))+']' for c in ch)+')'*(len(ch)-1)
            pr=f'r{t}{m}_{len(ch)-1}'
            for i in range(len(ch)-2,-1,-1): pr=f'chkL_app r{t}{m}_{i} ({pr})'
            o.append(f'theorem r{t}{m} : ∀ v < 225, {m} + sz v + (c{t}).μ ≤ 26 → chkR c{t} XL{m} (sz v) v ({m} + sz v + (c{t}).μ) (nth tl [] ({m} + sz v + (c{t}).μ)) = true :=\n  chkL_ok (vs := {L}) ({pr}) (by decide +kernel)\n\n')
        o.append('end Chess.R5.T.Typ\n'); nm=f'R6TabR{t}{g}'; open(R+nm+'.lean','w').write(''.join(o)); mods.append(nm)
    last=26-mu[t]
    o='\n'.join(f'import ChessBound.R6TabR{t}{g}' for g in range(len(grp)))+f'\n/-! # All rows of the certificate for {doc[t]} (generated) -/'+hd
    o+=f'theorem rows{t} : Rows c{t} := by\n  intro m hm\n  match m, hm with\n'
    o+='\n'.join(f'  | {m}, _ => exact ⟨XL{m}, X{m}_ok, r{t}{m}⟩' for m in range(last+1))
    o+='\n'+'\n'.join(f'  | {m}, _ => exact ⟨XL{m}, X{m}_ok, fun v _ h => absurd h (by show ¬ ({m} + sz v + {mu[t]} ≤ 26); omega)⟩' for m in range(last+1,27))
    o+='\n  | n + 27, h => exact absurd h (by omega)\n\nend Chess.R5.T.Typ\n'
    o=o.replace(f'import ChessBound.R6TabR{t}0',f'import ChessBound.R6TabEnd\nimport ChessBound.R6TabR{t}0',1)
    open(R+f'R6TabRow{t}.lean','w').write(o); mods.append(f'R6TabRow{t}')
open('mods.txt','w').write('\n'.join(mods)+'\n'); print(len(mods),mods)
