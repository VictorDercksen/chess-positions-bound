import ChessBound.R7RunGen
import ChessBound.R7CardR
/-!
# Programs that write the pairs of kings for castling, with the weights of `R7CardR`

These replace `addS3`, `addTopR` of `R7RunGen`, `R7Gen`. Nothing here is trusted.
-/

namespace Chess.R7.Gen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen

def nmW (X : String) : Name := if X.startsWith "E" then ``rkEW else ``rkIW
def phW (X : String) : Ph := .fac (nmW X) (if X.startsWith "E" then rkEW else rkIW)
/-- Values at the end: `nw` rooks of `M`, `nb` rooks of `D` on given squares. -/
def addTopW (X : String) (nw nb : Nat) : CommandElabM Unit := addTopL X s!"wtop{X}{nw}{nb}" (phW X) nw nb

/-- The runs for castling: rights `i` of `M`, `j` of `D`. `bad`: 0, or the factor for the bad shapes. -/
def famW (i j F R td z : Nat) : Fam :=
  let mks := rS (riN i) 0 ++ rS (riN j) 7
  let X := machP td
  let fl := fun (df dr : Nat) => if z == 0 then fileW mks F R df dr else fileWB mks F R df dr eB z
  { X, top := s!"wtop{X}{nR i}{nR j}", nm := (if z == 0 then "R" else "Q") ++ s!"{i}{j}_{F}{R}", far := 8
    ph := phW X, lim := 4
    fl := fun df dr => fl df dr
    flE := fun df dr => if z == 0 then mkAppN (c0 ``fileW) #[rksE i j, lit F, lit R, lit df, lit dr]
      else mkAppN (c0 ``fileWB) #[rksE i j, lit F, lit R, lit df, lit dr, lit eB, lit z]
    af := fun df dr d => oneBk (fl df dr d) [0] }

/-- `s3_i j_F R_df dr : Tab3W → OK → CardLE (PosR ...) v`. -/
def addS3W (i j F R df dr z : Nat) : CommandElabM Nat := do
  let td := ktyp df dr
  let φ := famW i j F R td 0; let ψ := famW i j F R td z
  let g := nR i; let h := nR j
  let x ← famPair φ F g h df dr ((Array.replicate 9 none).set! 8 (some (← topVcF φ g h (φ.flE 100 0))))
  let y ← famPair ψ F g h df dr ((Array.replicate 9 none).set! 8 (some (← topVcF ψ g h (ψ.flE 100 0))))
  let eb := EwB F R df dr eB; let ep := EwR F R df dr
  let den := 16 * 2 ^ 20 * 2 ^ 112 * z * ep * eb
  let v := cdiv (16 * z * eb * x + 6 * ep * y) den
  let C := cfg φ.X
  let ok := c0 (`Chess.C7 ++ Name.mkSimple φ.X ++ `OK)
  let phi := φ.ph.e g h
  let T := mkApp4 (c0 ``Tab3W) (lit C.lo) (lit C.hi) (c0 (nmW φ.X)) (c0 C.c)
  let tb ← apN ``Tab3W.at [(`lo, lit C.lo), (`hi, lit C.hi), (`L, c0 (nmW φ.X)), (`c, c0 C.c), (`tm, lit (ktyp F R)), (`td, lit td), (`nw, lit g), (`nb, lit h)] [.bvar 1, rflB]
  let pf ← apN ``S3W_pair [(`mw, rsE i 0), (`mb, rsE j 7), (`F, lit F), (`R, lit R), (`df, lit df), (`dr, lit dr), (`e, lit eB), (`z, lit z), (`c, c0 C.c), (`K, lit 112), (`φ, phi),
    (`X, lit x), (`Y, lit y), (`v, lit v)] [tb, .app (e7 s!"{φ.nm}_{df}{dr}_x") (.bvar 0), .app (e7 s!"{ψ.nm}_{df}{dr}_x") (.bvar 0), rflB, rflB]
  let ty := mkApp3 (mkConst ``Chess.Count.CardLE [0]) (c0 ``Board) (mkAppN (c0 ``PosR) #[rsE i 0, rsE j 7, lit F, lit R, lit df, lit dr]) (lit v)
  let nam := s!"s3_{i}{j}_{F}{R}_{df}{dr}"
  addT (c7 nam) (.forallE `T T (.forallE `M ok ty .default) .default) (.lam `T T (.lam `M ok pf .default) .default)
  logT s!"{nam} {v} bad per mille {1000 * 6 * ep * y / (16 * z * eb * x)}, z {z}" 0
  return v

def addCasW (i j lo n : Nat) : CommandElabM Unit := do
  for (F, R, df, dr) in ((casPairs i j).drop lo).take n do
    let td := ktyp df dr
    let z ← bestZ [2, 3, 4] (fun z => famW i j F R td z) (fun z => (1, z)) (nR i) (nR j) df dr
    discard <| addS3W i j F R df dr z

/-- Values at the end for castling: machine, rooks of `M`, rooks of `D`. -/
elab "r7_wtop " x:str a:num b:num : command => addTopW x.getString a.getNat b.getNat
/-- Castling: rights of `M` and `D`, first pair, number of pairs. -/
elab "r7_casw " i:num j:num lo:num n:num : command => addCasW i.getNat j.getNat lo.getNat n.getNat

end Chess.R7.Gen
