import ChessBound.Check
open Chess
/-! Evaluate the check conditions on FENs (stdin): N = NearCheck, T = TwoCheck, C(1), C(2), C(3), C(7). -/
def parseB (s : String) : Option Board := do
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
  if a.size = 64 then return fun s => a[s.val]! else none
def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut line ← stdin.getLine
  while line ≠ "" do
    let w := line.splitOn " "
    match parseB (w.getD 0 "") with
    | some b =>
      let p : Position := ⟨b, if w.getD 1 "" == "w" then .white else .black, ⟨false, false, false, false⟩, none⟩
      let f := fun (x : Bool) => if x then "1" else "0"
      IO.println (f (decide (NearCheck p)) ++ f (decide (TwoCheck p)) ++ f (decide (DoubleCheck 1 p)) ++
        f (decide (DoubleCheck 2 p)) ++ f (decide (DoubleCheck 3 p)) ++ f (decide (DoubleCheck 7 p)))
    | none => IO.println "bad"
    line ← stdin.getLine
