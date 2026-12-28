import ChessBound.E7Cert
import ChessBound.R6GenB
/-!
# Programs that write the rows of the exact pawn states for the odd files, with black pawns

`Chess.R7.Ep.RowsE{d}`, `tabE{d} : TabE d ...` for `d = 1, 3, 5, 7`. Nothing here is trusted.
-/

namespace Chess.R7.Ep.TabGen
open Lean Elab Command Meta Chess Chess.R5 Chess.R6 Chess.R7 Chess.R7.Ep Chess.R5.Gen Chess.R6.Gen

/-- Row of a state on file `d`, for the letters of `acE`. -/
def rowOfE (m : Mach) (d t : Nat) : Row :=
  let r := rowOf m d t
  if d % 2 == 0 then r else
    let π := m.rep[d]![t]!
    let f := fun (l : List (Nat × Gp)) => l.filterMap fun y =>
      let ρ := actG d π y.2
      if ρ.a > 8 || ρ.b > 8 then none else some (y.1, m.num[d + 1]![key ρ]!)
    { r with X := [[f (GB.getD 0 []), f (GB.getD 1 [])], [f (GB.getD 2 [])]] }

initialize rwERef : IO.Ref (Array (Array Row)) ← IO.mkRef #[]
def allRowsE : IO (Array (Array Row)) := do
  let r ← rwERef.get
  if r.size == 8 then return r
  let m ← mach
  let r := (Array.range 8).map fun d => (Array.range m.cnt[d]!).map (rowOfE m d)
  rwERef.set r; return r

def nE (s : String) : Name := `Chess.R7.Ep ++ Name.mkSimple s
/-- The rows of file `d`. -/
def rowsN (d : Nat) : Expr := if d % 2 == 0 then nmE s!"Rows{d}" else c0 (nE s!"RowsE{d}")
/-- `TabE` for file `d`. -/
def tabEP (d : Nat) : Expr := c0 (nE s!"tabE{d}")

def addTabE (d : Nat) : CommandElabM Unit := do
  let mc ← mach
  let t0 ← IO.monoMsNow
  let c := mc.cnt[d]!; let n := depth c; let n' := depth mc.cnt[d+1]!
  let T := nmE s!"Tb{d}"; let T' := nmE s!"Tb{d+1}"
  let ty := mkAppN (c0 ``TabE) #[lit n, lit d, lit c, T, T', rowsN d]
  if d % 2 == 0 then
    R5.Gen.addT (nE s!"tabE{d}") ty (← apN ``TabE.even [(`n, lit n), (`n', lit n'), (`d, lit d), (`m, lit c), (`T, T), (`T', T'), (`rows, rowsN d),
      (`rr, nmE s!"Rr{d}"), (`rr', nmE s!"Rr{d+1}")] [nmE s!"tabOK{d}", rflB])
  else
    let rows := (← allRowsE)[d]!
    R5.Gen.addE (nE s!"RowsE{d}") (pT (c0 ``Row) n) (treeE (c0 ``Row) (fun i => rowE rows[i]!) (rowE rows[0]!) c n 0 1)
    let p := natLam `q (mkApp3 (mkConst ``List.all [0]) natT (mkApp (c0 ``List.range) (lit 9)) (natLam `f
      (mkAppN (c0 ``chkQE) #[lit n, lit d, lit c, T, T', rowsN d, .bvar 1, .bvar 0])))
    let mut pf := mkApp (c0 ``below_zero) p
    for a in List.range 64 do
      R5.Gen.addT (nE s!"tabEc{d}_{a}") (isTrue (mkApp3 (c0 ``allR) p (lit a) (lit 1))) rflB
      pf := mkApp5 (c0 ``below_add) p (lit a) (lit 1) pf (c0 (nE s!"tabEc{d}_{a}"))
    R5.Gen.addT (nE s!"tabEc{d}") (.forallE `t natT (.forallE `h (mkApp4 (mkConst ``LT.lt [0]) natT (c0 ``instLTNat) (.bvar 0) (lit 64))
      (isTrue (.app p (.bvar 1))) .default) .default) pf
    R5.Gen.addT (nE s!"tabE{d}") ty (← apN ``TabE.odd [(`n, lit n), (`d, lit d), (`m, lit c), (`T, T), (`T', T'), (`rows, rowsN d)] [c0 (nE s!"tabEc{d}"), rflB])
  logT s!"rows of file {d}" t0

elab "e7_tab " d:num : command => addTabE d.getNat

end Chess.R7.Ep.TabGen
