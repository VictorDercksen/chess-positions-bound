import ChessBound.R9Cert
import ChessBound.E7TabGen
/-!
# Programs that write the rows of the exact pawn states for changed colors, for all files

`Chess.R7.W.C.RowsB{d}` (even files; the odd ones have `Ep.RowsE{d}`), `tabW{d} : TabW d ...`. Nothing here is trusted.
-/

namespace Chess.R7.W.C.TabGen
open Lean Elab Command Meta Chess Chess.R5 Chess.R6 Chess.R7 Chess.R7.Ep Chess.R5.Gen Chess.R6.Gen

/-- Row of a state on file `d`, with changed colors in the types 7 to 9. -/
def rowOfB (m : Mach) (d t : Nat) : Row :=
  let r := rowOf m d t
  let π := m.rep[d]![t]!
  let f := fun (l : List (Nat × Gp)) => l.filterMap fun y =>
    let ρ := actG d π y.2
    if ρ.a > 8 || ρ.b > 8 then none else some (y.1, m.num[d + 1]![key ρ]!)
  { r with X := [[f (Ep.GB.getD 0 []), f (Ep.GB.getD 1 [])], [f (Ep.GB.getD 2 [])]] }

initialize rwBRef : IO.Ref (Array (Array Row)) ← IO.mkRef #[]
def allRowsB : IO (Array (Array Row)) := do
  let r ← rwBRef.get
  if r.size == 8 then return r
  let m ← mach
  let r := (Array.range 8).map fun d => (Array.range m.cnt[d]!).map (rowOfB m d)
  rwBRef.set r; return r

def nW (s : String) : Name := `Chess.R7.W.C ++ Name.mkSimple s
/-- The rows of file `d`: real colors, changed colors. -/
def rowsA (d : Nat) : Expr := nmE s!"Rows{d}"
def rowsB (d : Nat) : Expr := if d % 2 == 0 then c0 (nW s!"RowsB{d}") else c0 (`Chess.R7.Ep ++ Name.mkSimple s!"RowsE{d}")
def tabWP (d : Nat) : Expr := c0 (nW s!"tabW{d}")

def addTabW (d : Nat) : CommandElabM Unit := do
  let mc ← mach
  let t0 ← IO.monoMsNow
  let c := mc.cnt[d]!; let n := depth c; let n' := depth mc.cnt[d+1]!
  let T := nmE s!"Tb{d}"; let T' := nmE s!"Tb{d+1}"
  let chk ← if d % 2 == 1 then pure (c0 (`Chess.R7.Ep ++ Name.mkSimple s!"tabEc{d}")) else do
    let rows := (← allRowsB)[d]!
    R5.Gen.addE (nW s!"RowsB{d}") (pT (c0 ``Row) n) (treeE (c0 ``Row) (fun i => rowE rows[i]!) (rowE rows[0]!) c n 0 1)
    let p := natLam `q (mkApp3 (mkConst ``List.all [0]) natT (mkApp (c0 ``List.range) (lit 9)) (natLam `f
      (mkAppN (c0 ``Ep.chkQE) #[lit n, lit d, lit c, T, T', rowsB d, .bvar 1, .bvar 0])))
    let mut pf := mkApp (c0 ``below_zero) p
    for a in List.range 64 do
      R5.Gen.addT (nW s!"tabBc{d}_{a}") (isTrue (mkApp3 (c0 ``allR) p (lit a) (lit 1))) rflB
      pf := mkApp5 (c0 ``below_add) p (lit a) (lit 1) pf (c0 (nW s!"tabBc{d}_{a}"))
    R5.Gen.addT (nW s!"tabBc{d}") (.forallE `t natT (.forallE `h (mkApp4 (mkConst ``LT.lt [0]) natT (c0 ``instLTNat) (.bvar 0) (lit 64))
      (isTrue (.app p (.bvar 1))) .default) .default) pf
    pure (c0 (nW s!"tabBc{d}"))
  R5.Gen.addT (nW s!"tabW{d}") (mkAppN (c0 ``TabW) #[lit n, lit n, lit d, lit c, T, T', rowsA d, rowsB d])
    (← apN ``TabW.of [(`n, lit n), (`n', lit n'), (`m', lit n), (`d, lit d), (`m, lit c), (`m2, lit c), (`T, T), (`T', T'), (`rows, rowsA d), (`rows', rowsB d),
      (`rr, nmE s!"Rr{d}"), (`rr', nmE s!"Rr{d+1}")] [nmE s!"tabOK{d}", chk])
  logT s!"rows of file {d}" t0

elab "r9_tab " d:num : command => addTabW d.getNat

end Chess.R7.W.C.TabGen
