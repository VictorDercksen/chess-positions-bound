import KEval
/-! Timing of the tables that are shared by all king squares. -/
open Lean Elab Command Meta Chess Chess.KP
set_option maxRecDepth 1000000
set_option Elab.async false
set_option exponentiation.threshold 100000000
def nl (n : Nat) : TSyntax `num := Syntax.mkNumLit (toString n)
def thm (nm : String) (t : CommandElabM Term) : CommandElabM Syntax := do
  let id := mkIdent (.mkSimple nm)
  let t ← t
  `(command| theorem $id : $t = true := by decide +kernel)

def flatP (P : Plan) : Vec := P.map fun l => l.map fun p =>
  p.1 ++ [99] ++ p.2.flatMap fun (j, a, b, m) => [j, a, b, m]
def flatT (T : List Tab) : Vec := T.map fun t => t.map fun p =>
  (p.1.flatMap fun e => [e.1, e.2]) ++ [99] ++ p.2.flatMap fun e => [e.1, e.2]

run_cmd do
  let mut tot := 0
  for j in List.range 8 do
    let n := Name.mkSimple s!"P{j}"
    addLit n (plan kA5 j)
    tot := tot + (← timed s!"plan {j}" (thm s!"Pok{j}" `(eqV (flatP (plan kA5 $(nl j))) (flatP $(mkIdent n)))))
  for v in List.range 7 do
    let n := Name.mkSimple s!"C{v}"
    addLit n (Chess.KP.ccTab 40 v)
    tot := tot + (← timed s!"cc {v}" (thm s!"Cok{v}"
      `(eqV (List.flatten (Chess.KP.ccTab 40 $(nl v))) (List.flatten $(mkIdent n)))))
  IO.println s!"plans and cc: {tot} ms"

run_cmd do
  let r := 3
  for (n, i) in [(4, 4), (4, 2), (4, 1)] do
    let T := (fileT 120 r n i).map Chess.KP.split
    let nm := Name.mkSimple s!"T{i}"
    addLit nm T
    discard <| timed s!"file table rank {r} distance {i} of {n}" (thm s!"Tok{i}"
      `(eqV (flatT ((fileT 120 $(nl r) $(nl n) $(nl i)).map Chess.KP.split)) (flatT $(mkIdent nm))))
