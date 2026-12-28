import ChessBound.R7RunGen
import ChessBound.R7Hyp
/-! TEST of the assembly programs only: the theorems for the pairs are replaced by axioms. Not part of the library. -/
set_option maxRecDepth 100000
set_option Elab.async false
open Lean Elab Command Chess Chess.R7 Chess.R7.Gen Chess.R6 Chess.R5 Chess.R5.Gen Chess.R6.Gen
def axT (n : Name) (hy : List Expr) (P : Expr) (v : Nat) : CommandElabM Unit := liftCoreM do
  let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) P (lit v)
  addDecl (.axiomDecl { name := n, levelParams := [], type := hy.foldr (fun h t => .forallE `h h t .default) ty, isUnsafe := false })
def tE (t : Name) (X : String) (L : Name) : Expr := let C := cfg X; mkApp4 (c0 t) (lit C.lo) (lit C.hi) (c0 L) (c0 C.c)
def okE (X : String) : Expr := c0 (`Chess.C7 ++ Name.mkSimple X ++ `OK)
run_cmd do
  for i in List.range 4 do for j in List.range 4 do
    if i + j != 0 then
      for (F, R, df, dr) in casPairs i j do
        let X := machP (ktyp df dr)
        axT (c7 s!"s3_{i}{j}_{F}{R}_{df}{dr}") [tE ``Tab3 X (cfg X).r, okE X] (mkAppN (c0 ``PosR) #[rsE i 0, rsE j 7, lit F, lit R, lit df, lit dr]) (10 ^ 39 + F + df)
  for F in List.range 8 do for R in List.range 8 do
    for i in List.range 32 do
      let df := i / 8; let dr := i % 8
      unless adjK F R df dr do
        let X := machOf (ktyp df dr); let Y := machP (ktyp df dr)
        let sq := #[lit 4, lit F, lit R, lit df, lit dr]
        axT (c7 s!"s1_{F}{R}_{df}{dr}") [tE ``Tab1 X (cfg X).f, okE X, okE Y] (mkAppN (c0 ``PosS) sq) (10 ^ 41 + i)
        axT (c7 s!"s2_{F}{R}_{df}{dr}") [tE ``Tab2 X (cfg X).m, okE Y] (mkAppN (c0 ``PosP) sq) (10 ^ 40 + i)
r7_casok
run_cmd do for F in List.range 8 do for R in List.range 8 do addSq F R
r7_final
#check @Chess.R7.count7
#print axioms Chess.R7.cas
