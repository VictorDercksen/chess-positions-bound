#!/usr/bin/env python3
"""mkfinal.py : writes ChessBound/LinesMain.lean (final theorem, bound as a numeral) and its import in ChessBound.lean.
The number is taken from the type of `Chess.R7.count7` in the compiled module R7Count (needs its .olean), not from a log.
mkfinal.py --test : the same file for a stand-in of `count7` (hypothesis, number 7), written to standard output."""
import subprocess,os,sys,re
W=os.environ.get('R6J','/home/claude/wt-r6j')+'/'; os.chdir(W)
env=dict(os.environ,PATH='/home/claude/toolchain/lean-4.37.1-linux/bin:'+os.environ['PATH'],LEAN_PATH=W+'.lake/build/lib/lean')
Q='''import ChessBound.R7Count
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let t := (← getConstInfo `Chess.R7.count7).type
  let some e := t.find? (·.isAppOf ``Fin) | throwError "no Fin"
  let n ← match e.appArg!.rawNatLit? with
    | some n => pure n
    | none => match ← getNatValue? e.appArg! with
      | some n => pure n
      | none => throwError "no number"
  logInfo m!"BOUND {n}"
'''
def text(n,test=False):
    a=f'{n:.4e}'.split('e+'); s=f'{a[0]} * 10 ^ {int(a[1])}'
    return f'''import ChessBound.R7Count
import ChessBound.R7Hy
/-!
# At most {n} (about {s}) chess positions are reachable

`reachable_card_lines`: conditions on all lines through both kings together. For each pair of squares of the kings the boards are counted by the classes
of the men with regard to both kings; exact tables bound the ways to choose the officers (`R6TabE`, `R6CrTab`), five machines bound the sum over all boards
(`R7Cert`), and the runs for the 64 squares are evaluated by the kernel (`R7Count`).
-/

namespace Chess

/-- At most `{n}` (about {s}) chess positions are reachable. -/
theorem reachable_card_lines : ∃ f : {{p : Position // Reachable p}} →
    Fin {n}, Function.Injective f :=
  R7.count7 R7.hy

/-- The bound is below that of `reachable_card_joint`. -/
theorem lines_lt : {n} < 989628016790905109130406427680813272172134616 := by decide

end Chess
'''
if '--test' in sys.argv: print(text(737382000000000000000000000000000000000000000)); sys.exit()
open('/tmp/bound.lean','w').write(Q)
r=subprocess.run(['nice','-n','10','lean','/tmp/bound.lean'],env=env,capture_output=True,text=True)
m=re.search(r'BOUND (\d+)$',r.stdout,re.M)
if not m: sys.exit('no bound: '+r.stdout[-500:]+r.stderr[-500:])
open('ChessBound/LinesMain.lean','w').write(text(int(m[1])))
s=open('ChessBound.lean').read(); l='import ChessBound.LinesMain\n'
if l not in s: open('ChessBound.lean','w').write(s.rstrip('\n')+'\n'+l)
print('LinesMain.lean written, bound',m[1])
