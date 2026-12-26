import ChessBound.KAuto
open Chess
def parseB (s : String) : Option Board := do
  let rows := (s.splitOn "/").reverse
  let mut a : Array (Option Piece) := #[]
  for r in rows do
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
    match parseB (line.splitOn " ").head! with
    | some b => IO.println (if men b + kA5.val (column b) ≤ 32 then "1" else "0")
    | none => IO.println "bad"
    line ← stdin.getLine
