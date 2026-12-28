import ChessSolve.Solver

/-! Reads lines `fen <tab> W|L <tab> tree` and counts the positions whose tree is accepted by `Chess.solve`.
Reading and printing are not verified; `solve_sound` is the theorem behind each accepted line. -/

open Chess

def sqOf (a b : Char) : Option Sq := mkSq (Int.ofNat a.toNat - 97) (Int.ofNat b.toNat - 49)

def pieceOf (c : Char) : Option Piece :=
  let k : Option Kind := match c.toLower with
    | 'p' => some .pawn | 'n' => some .knight | 'b' => some .bishop
    | 'r' => some .rook | 'q' => some .queen | 'k' => some .king | _ => none
  k.map fun k => ⟨if c.isUpper then .white else .black, k⟩

def parseFen (s : String) : Option Position := do
  let b :: t :: c :: e :: _ := (s.splitOn " ") | none
  let mut a : Array (Option Piece) := Array.replicate 64 none
  let mut r := 7
  let mut f := 0
  for ch in b.toList do
    if ch == '/' then r := r - 1; f := 0
    else if ch.isDigit then f := f + (ch.toNat - 48)
    else a := a.set! (8 * r + f) (pieceOf ch); f := f + 1
  let ep := match e.toList with | [x, y] => sqOf x y | _ => none
  let has (x : Char) := c.toList.contains x
  return ({ board := fun s => a[s.val]!, turn := if t == "w" then .white else .black,
            castling := ⟨has 'K', has 'Q', has 'k', has 'q'⟩, ep := ep } : Position)

def moveOf (s : String) : Option Move := do
  match s.toList with
  | a :: b :: c :: d :: r =>
    let k : Option Kind := match r with
      | ['q'] => some .queen | ['r'] => some .rook | ['b'] => some .bishop | ['n'] => some .knight | _ => none
    return ⟨← sqOf a b, ← sqOf c d, k⟩
  | _ => none

/-- Tokens: `#`, `(m`, `(r`, `)`, moves. -/
def tokens (s : String) : List String :=
  ((s.replace ")" " ) ").splitOn " ").filter (· != "")

mutual
partial def pTree : List String → Option (Tree × List String)
  | "#" :: l => some (.mate, l)
  | "(m" :: m :: l => do
    let (t, l) ← pTree l
    match l with
    | ")" :: l => return (.move (← moveOf m) t, l)
    | _ => none
  | "(r" :: l => do let (x, l) ← pList l #[]; return (.reply x.toList, l)
  | _ => none
partial def pList (l : List String) (a : Array (Move × Tree)) : Option (Array (Move × Tree) × List String) :=
  match l with
  | ")" :: l => some (a, l)
  | m :: l => do let (t, l) ← pTree l; pList l (a.push (← moveOf m, t))
  | [] => none
end

def main (args : List String) : IO Unit := do
  let h ← IO.getStdin
  let quiet := args.contains "-q"
  let mut n := 0; let mut ok := 0; let mut bad := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    n := n + 1
    match line.trimAscii.toString.splitOn "\t" with
    | fen :: r :: rest =>
      if r == "W" || r == "L" then
        match parseFen fen, pTree (tokens (rest.getLastD "")) with
        | some p, some (t, _) =>
          let want := if r == "W" then p.turn else p.turn.opp
          if solve t p == some want then ok := ok + 1
          else bad := bad + 1; IO.println s!"REJECTED {fen}"
        | _, _ => bad := bad + 1; IO.println s!"UNREADABLE {fen}"
      unless quiet do if n % 1000 == 0 then IO.println s!"{n} lines, {ok} proved"; (← IO.getStdout).flush
    | _ => pure ()
  IO.println s!"{n} positions, {ok} with a proved winner, {bad} rejected"
