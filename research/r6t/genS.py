R='/home/claude/wt-r6t/ChessBound/'
hd='''
namespace Chess.R5.T.Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false
'''
def mt(name,n): return '\n'.join(f'  | {i}, _ => exact {name}{i}' for i in range(n))+f'\n  | n + {n}, h => exact absurd h (by omega)'
def basic(t,P):
    o=[f'theorem p0{t} : chkP0 {P} = true := by decide +kernel',f'theorem mono{t} : chkMonoP {P} = true := by decide +kernel']
    o+=[f'theorem f{t}{i} : chkF (cfP {P}) {i} = true := by decide +kernel' for i in range(16)]
    o.append(f'theorem fA{t} : ∀ F < 16, chkF (cfP {P}) F = true := by\n  intro F hF\n  match F, hF with\n'+mt(f'f{t}',16))
    return o
def us(t,expr):
    o=[f'theorem s{t}{i} : {expr} {i} = true := by decide +kernel' for i in range(17)]
    o.append(f'theorem sA{t} : ∀ u < 17, {expr} u = true := by\n  intro u hu\n  match u, hu with\n'+mt(f's{t}',17))
    return o
docs={'S':'at most one attacker','A':'two marked men, all types of patterns but `bO`','B':'two marked men, pattern `bO`','Q':'one marked man'}
exprs={'S':'chkU true 1 5 (limS cmS)','A':'chkU2 cmA 4000 14 tyA','B':'chkU2 cmB 1 14 tyB','Q':'chkU2 cmQ 1 15 tyQ'}
for t in 'SABQ':
    s=f'import ChessBound.R6TabTy\n/-! # Kernel checks for the letters of `M`: {docs[t]} (generated list) -/\n'+hd+'\n'
    s+='\n'.join(basic(t,'cm'+t)+us(t,exprs[t]))+'\n\nend Chess.R5.T.Typ\n'
    open(R+f'R6TabChk{t}.lean','w').write(s)
