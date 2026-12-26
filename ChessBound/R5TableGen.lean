import Lean
import ChessBound.R5TableKer
/-!
# Table of auxiliary numbers for the check of the constants (generated)

`PDt` at `g, u, r`: `PD u r (g + r - u)`. The program is not trusted, see `PDt_ok` in `R5TablePD`.
-/

namespace Chess.R5.T
open Lean Elab Command

def natT : Expr := mkConst ``Nat
def listT (e : Expr) : Expr := mkApp (mkConst ``List [0]) e
def listE (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a b => mkApp3 (mkConst ``List.cons [0]) ty a b) (mkApp (mkConst ``List.nil [0]) ty)

/-- Digits in base `2^b`. -/
def digs (b n x : Nat) : Array Nat := Id.run do
  let mut a := #[]
  let mut y := x
  for _ in [0:n] do
    a := a.push (y % 2 ^ b); y := y >>> b
  return a

elab "mkPD" : command => do
  let c := (wdP.map (digs 32 2025)).toArray
  let mut t : Array Nat := Array.replicate (17 * 17 * 16) 0
  for v in [0:225] do
    let l := lamD v
    for (w, j, r) in ent (tri v) do
      for F in [0:16] do
        let mut x := 0
        for e in [0:9] do x := x + c[F]![9 * ix j + e]! <<< (144 * 225 * e)
        t := t.modify ((sz v * 17 + r) * 16 + F) (· + (x * (w * l)) <<< (144 * v))
  let e := listE (listT (listT natT)) ((List.range 32).map fun g => listE (listT natT) ((List.range 17).map fun u =>
    listE natT ((List.range (u + 1)).map fun r => mkRawNatLit
      (if u ≤ g + r ∧ g + r - u < 16 then t[(u * 17 + r) * 16 + (g + r - u)]! else 0))))
  let v := ShareCommon.shareCommon' e
  liftCoreM do addDecl (.defnDecl { name := `Chess.R5.T.PDt, levelParams := [], type := listT (listT (listT natT)), value := v, hints := .abbrev, safety := .safe })

mkPD

end Chess.R5.T
