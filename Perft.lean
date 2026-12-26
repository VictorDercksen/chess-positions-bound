import ChessBound.Rules
/-! Checks the executable rules against published perft counts. Positions and counts are from
https://www.chessprogramming.org/Perft_Results -/
open Chess

def freeze (p : Position) : Position :=
  let a := (Array.finRange 64).map p.board
  { p with board := fun s => a[s.val]! }

def moves (p : Position) : List Move :=
  allSq.flatMap fun s =>
    if (p.board s).any (fun q => q.color == p.turn) then
      allSq.flatMap fun t =>
        [none, some .knight, some .bishop, some .rook, some .queen].filterMap fun k =>
          let m : Move := ⟨s, t, k⟩
          if legal p m then some m else none
    else []

partial def perft (p : Position) : Nat → Nat
  | 0 => 1
  | 1 => (moves p).length
  | n+1 => (moves p).foldl (fun a m => a + perft (freeze (apply p m)) n) 0

def pieceOf (c : Char) : Option Piece :=
  let col := if c.isUpper then Color.white else .black
  match c.toLower with
  | 'p' => some ⟨col, .pawn⟩ | 'n' => some ⟨col, .knight⟩ | 'b' => some ⟨col, .bishop⟩
  | 'r' => some ⟨col, .rook⟩ | 'q' => some ⟨col, .queen⟩ | 'k' => some ⟨col, .king⟩
  | _ => none

/-- `rows` lists ranks 8 to 1, with `.` for empty squares. -/
def ofRows (rows : List String) (turn : Color) (c : Castling) (ep : Option Sq := none) : Position :=
  let a := (rows.reverse.flatMap String.toList).toArray.map pieceOf
  { board := fun s => a[s.val]!, turn := turn, castling := c, ep := ep }

def tests : List (String × Position × List Nat) := [
  ("initial", freeze initial, [20, 400, 8902, 197281]),
  ("kiwipete", ofRows ["r...k..r","p.ppqpb.","bn..pnp.","...PN...",".p..P...","..N..Q.p","PPPBBPPP","R...K..R"]
    .white ⟨true,true,true,true⟩, [48, 2039, 97862]),
  ("position3", ofRows ["........","..p.....","...p....","KP.....r",".R...p.k","........","....P.P.","........"]
    .white ⟨false,false,false,false⟩, [14, 191, 2812, 43238]),
  ("position4", ofRows ["r...k..r","Pppp.ppp",".b...nbN","nP......","BBP.P...","q....N..","Pp.P..PP","R..Q.RK."]
    .white ⟨false,false,true,true⟩, [6, 264, 9467]),
  ("position5", ofRows ["rnbq.k.r","pp.Pbppp","..p.....","........","..B.....","........","PPP.NnPP","RNBQK..R"]
    .white ⟨true,true,false,false⟩, [44, 1486, 62379])]

def main : IO UInt32 := do
  let mut ok := true
  for (name, p, want) in tests do
    let mut d := 1
    for w in want do
      let g := perft p d
      IO.println s!"{name} depth {d}: {g} (expected {w}) {if g == w then "ok" else "FAIL"}"
      (← IO.getStdout).flush
      if g != w then ok := false
      d := d + 1
  return if ok then 0 else 1
