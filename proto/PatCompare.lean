import ChessBound.CheckPat
open Chess Chess.DC
/-! `pats DK`: the list of patterns, one line `K ty x y | empty squares` each (squares 8 * file + rank as in patrule.cpp).
`check DK`: 1 or 0 for each FEN on stdin, `ExactCheck DK` evaluated with the patterns precomputed for the 64 squares. -/
def parseB (s : String) : Option (Array (Option Piece)) := do
  let mut a : Array (Option Piece) := #[]
  for r in (s.splitOn "/").reverse do
    for ch in r.toList do
      if ch.isDigit then a := a ++ Array.replicate (ch.toNat - 48) none
      else
        let c := if ch.isUpper then Color.white else .black
        let k ← match ch.toLower with
          | 'p' => some Kind.pawn | 'n' => some .knight | 'b' => some .bishop
          | 'r' => some .rook | 'q' => some .queen | 'k' => some .king | _ => none
        a := a.push (some ⟨c, k⟩)
  if a.size = 64 then return a else none
def tr (s : Sq) : Nat := 8 * file s + rank s
def tyN : PTy → Nat | .kO => 0 | .kD => 1 | .bO => 2 | .rD => 3 | .pO => 4 | .prO => 5 | .prD => 6 | .ep => 7
def main (args : List String) : IO Unit := do
  let DK := (args.getD 1 "3").toNat!
  if args.getD 0 "" == "pats" then
    for K in allSq do
      for q in pats DK K do
        let e := ((q.empty K).map tr).mergeSort
        IO.println s!"{tr K} {tyN q.ty} {tr q.x} {tr q.y} {e}"
    return
  let stdin ← IO.getStdin
  let slow := args.getD 0 "" == "slow"
  let P : Array (List Pat) := (allSq.map (pats DK)).toArray
  let mut line ← stdin.getLine
  while line.trimAscii.toString ≠ "" do
    let w := line.splitOn " "
    match parseB (w.getD 0 "") with
    | some a =>
      let b : Board := fun s => a[s.val]!
      let t := if w.getD 1 "" == "w" then Color.white else .black
      let r := if slow then decide (ExactCheck DK ⟨b, t, ⟨false, false, false, false⟩, none⟩) else
        atKing ⟨b, t, ⟨false, false, false, false⟩, none⟩ fun k =>
          let c := t.opp
          let l := nearCheckers DK b c k
          decide (l.length ≤ 1) || (P[(side c k).val]!).any fun q => q.fits b c k &&
            (l == [side c q.x, side c q.y] || l == [side c q.y, side c q.x])
      IO.println (if r then "1" else "0")
    | none => IO.println "bad"
    line ← stdin.getLine
