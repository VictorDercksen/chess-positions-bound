import ChessBound.Rules

/-! S10. Answer queries with the executable rules, independently of the
Python generator. The initial position comes from Rules.lean. -/
open Chess

def symbol : Kind → Char
  | .pawn => 'p' | .knight => 'n' | .bishop => 'b'
  | .rook => 'r' | .queen => 'q' | .king => 'k'

def squareChar : Option Piece → Char
  | none => '.'
  | some q => if q.color == .white then (symbol q.kind).toUpper else symbol q.kind

def piece (x : Char) : Option Piece := do
  let k ← [.pawn, .knight, .bishop, .rook, .queen, .king].find?
    (fun (k : Kind) => symbol k == x.toLower)
  return ⟨if x.isUpper then .white else .black, k⟩

def key (p : Position) : String :=
  let r := p.castling
  let flags := [r.wk, r.wq, r.bk, r.bq].map fun v => if v then '1' else '0'
  let turn := if p.turn == .white then "w" else "b"
  let ep := (p.ep.map fun s => toString s.val).getD "-"
  String.ofList (allSq.map fun s => squareChar (p.board s)) ++ turn ++ String.ofList flags ++ ep

def parseKey (s : String) : Option Position := do
  let a := s.toList.toArray
  guard (a.size ≥ 70)
  let b := (a.extract 0 64).map piece
  let t := if a[64]! == 'w' then Color.white else .black
  let ep := (String.ofList (a.toList.drop 69)).toNat?.bind (fun n => if h : n < 64 then some ⟨n, h⟩ else none)
  let p : Position := ⟨fun i => b[i.val]!, t,
    ⟨a[65]! == '1', a[66]! == '1', a[67]! == '1', a[68]! == '1'⟩, ep⟩
  guard (key p == s)
  return p

-- As in Perft.lean, scan every pair of squares. Only a pawn ending on
-- its last rank can promote. Rules.isPromo excludes kings and pawns.
def answers (p : Position) : List String := Id.run do
  let mut out := []
  for src in allSq do
    let some q := p.board src | continue
    if q.color != p.turn then continue
    for dst in allSq do
      let promos : List (Option Kind) :=
        if q.kind == .pawn && rank dst == lastRank p.turn then
          [some .knight, some .bishop, some .rook, some .queen]
        else [none]
      for promo in promos do
        let m : Move := ⟨src, dst, promo⟩
        if legal p m then
          let tag := (promo.map fun k => String.singleton (symbol k)).getD "-"
          out := s!"{src.val},{dst.val},{tag}:{key (apply p m)}" :: out
  return out

def main : IO Unit := do
  IO.println (key initial)
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some p := parseKey line.trimAscii.toString | throw (IO.userError "bad key")
    let label := if kingSafe p.board p.turn then "safe" else "check"
    IO.println (String.intercalate " " (label :: answers p))
