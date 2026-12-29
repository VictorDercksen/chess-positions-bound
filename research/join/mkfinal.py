#!/usr/bin/env python3
"""mkfinal.py STAGE : writes the module with the final theorem of a stage (bound as a numeral) and its import in ChessBound.lean.
A: LinesMain, `reachable_card_lines`, from `count7` (R7Count), tables R7Hy. B: LinesMainB, `reachable_card_lines_b`, from `count8` (R8Final), R8Hy.
C: LinesMainC, `reachable_card_lines_c`, from `countC` (R9Final), R9Hy. The number is taken from the type of the count in the compiled module, not from a log.
mkfinal.py STAGE --test : the same text with a stand-in number, to standard output. mkfinal.py STAGE --names : module, theorem, modules needed."""
import subprocess,os,sys,re
W=os.environ.get('R6J','/home/claude/wt-r6j')+'/'; os.chdir(W)
env=dict(os.environ,PATH='/home/claude/toolchain/lean-4.37.1-linux/bin:'+os.environ['PATH'],LEAN_PATH=W+'.lake/build/lib/lean')
ST={'A':('LinesMain','reachable_card_lines','R7Count','count7','R7Hy','R7.count7 R7.hy'),
 'B':('LinesMainB','reachable_card_lines_b','R8Final','count8','R8Hy','R7.count8 R7.hy8 R7.hyE'),
 'C':('LinesMainC','reachable_card_lines_c','R9Final','countC','R9Hy','R7.countC R7.hyC R7.hyE')}
MO,TH,CM,CN,HY,PF=ST[sys.argv[1]]
DOC={'A':'''`R6TabE`, `R6CrTab`: exact tables for the officers. `R7Cert`: five machines bound the sum over all boards. `R7Count`: runs for the 64 squares.''',
 'B':'''`R6TabE`, `R6CrTab`: exact tables for the officers; `R8Tab`: own table for two checkers, whose lines are followed on the file and the rank of the king.
Machines `R7Cert`, `R8CF2All`, `R8CJ2All`, en passant `E7All`. `R8Final`: the count, evaluated by the kernel.''',
 'C':'''As `LinesMainB`; in addition positions with a checking pawn are counted by themselves (`R8ZTab`: table, `R9CE3All`, `R9CI3All`: machines). `R9Final`: the count.'''}[sys.argv[1]]
if '--names' in sys.argv: print(MO,TH,CM,HY); sys.exit()
Q='''import ChessBound.CMOD
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let t := (← getConstInfo `Chess.R7.CNAME).type
  let some e := t.find? (·.isAppOf ``Fin) | throwError "no Fin"
  let n ← match e.appArg!.rawNatLit? with
    | some n => pure n
    | none => match ← getNatValue? e.appArg! with
      | some n => pure n
      | none => throwError "no number"
  logInfo m!"BOUND {n}"
'''.replace('CMOD',CM).replace('CNAME',CN)
def text(n,test=False):
    a=f'{n:.4e}'.split('e+'); s=f'{a[0]} * 10 ^ {int(a[1])}'
    return f'''import ChessBound.{CM}
import ChessBound.{HY}
/-!
# At most {n} (about {s}) chess positions are reachable

`{TH}`: conditions on all lines through both kings together. For each pair of squares of the kings the boards are counted by the classes of the men with regard to
both kings.

{DOC}
-/

namespace Chess

/-- At most `{n}` (about {s}) chess positions are reachable. -/
theorem {TH} : ∃ f : {{p : Position // Reachable p}} →
    Fin {n}, Function.Injective f :=
  {PF}

/-- The bound is below that of `reachable_card_joint`. -/
theorem {TH}_lt : {n} < 989628016790905109130406427680813272172134616 := by decide

end Chess
'''
if '--test' in sys.argv: print(text(737382000000000000000000000000000000000000000)); sys.exit()
open('/tmp/bound_'+MO+'.lean','w').write(Q)
r=subprocess.run(['nice','-n','10','lean','/tmp/bound_'+MO+'.lean'],env=env,capture_output=True,text=True)
m=re.search(r'BOUND (\d+)$',r.stdout,re.M)
if not m: sys.exit('no bound: '+r.stdout[-500:]+r.stderr[-500:])
open(f'ChessBound/{MO}.lean','w').write(text(int(m[1])))
s=open('ChessBound.lean').read(); l=f'import ChessBound.{MO}\n'
if l not in s: open('ChessBound.lean','w').write(s.rstrip('\n')+'\n'+l)
print(f'{MO}.lean written, bound',m[1])
