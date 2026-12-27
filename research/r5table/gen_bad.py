import json
v=json.load(open('/home/claude/r3/tracks/tableT/badv3.json'))['v']
o='''import ChessBound.R5TableBadS
/-!
# The bad shapes, part 3: evaluation (kernel checks, generated list)

`vB F R`: bound for the boards with a bad shape, `M`'s king on `(F, R)`, `D`'s king on files a to d.
-/

namespace Chess.R5
open Count T

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def vB (F R : Nat) : Nat := ([%s].getD F []).getD R 0

theorem chkH_ok : chkH = true := by decide +kernel
'''%',\n  '.join('['+', '.join(str(v[8*f+r]) for r in range(8))+']' for f in range(8))
for f in range(8):
    for r in range(8): o+='theorem b%d_%d : Nat.ble (valW (WFk %d %d)) (vB %d %d) = true := by decide +kernel\n'%(f,r,f,r,f,r)
o+='''
theorem vB_ok : ∀ F < 8, ∀ R < 8, valW (WFk F R) ≤ vB F R := by
  intro F hF R hR
  apply Nat.le_of_ble_eq_true
  match F, hF, R, hR with
'''
for f in range(8):
    for r in range(8): o+='  | %d, _, %d, _ => exact b%d_%d\n'%(f,r,f,r)
o+='''  | n + 8, h, _, _ => exact absurd h (by omega)
  | _, _, n + 8, h => exact absurd h (by omega)

/-- At most this many boards in normal form with `D`'s king on files a to d have a bad shape, if the table is correct. -/
theorem bad_card' (hN : PlainOK) : CardLE BadHalf %d :=
  (bad_half hN chkH_ok vB vB_ok).mono (fun _ h => h) (by decide +kernel)

end Chess.R5
'''%sum(v)
open('/home/claude/wt-r5t/ChessBound/R5TableBadK.lean','w').write(o)
