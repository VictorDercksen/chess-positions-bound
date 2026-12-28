import ChessBound.Check
/-!
# The exact patterns of double checks

Seen from the side that gives check: for the attacker White squares are taken as they are, for Black the
ranks are reversed (`side`). `allPats K` is the finite list of all pairs of squares `x`, `y` from which two
men can check a king on `K` after a legal move: `x` is a slider discovered by the last move, whose source
square is one of the empty squares between `K` and `x`, and

* `kO`, `kD`: `y` is a knight that came from this source square;
* `bO`, `rD`: `y` is a bishop (and `x` on a rank or file), a rook (and `x` on a diagonal) that came from it;
* `pO`: `y` is a pawn that captured, the source square is two squares below the king;
* `prO`, `prD`: `y` is a man promoted on the last rank;
* `ep`: `x` and `y` were both discovered by a capture en passant.

`O` means that `x` is on a rank or file of the king, `D` that it is on a diagonal. `pats DK K` are the patterns
with sliders at distance at most `DK`. The squares between the king and the two men are empty (`Pat.empty`).
-/

namespace Chess.DC

/-- The same rank seen from the other side of the board. -/
def flipR (s : Sq) : Sq := ⟨8 * (7 - s.val / 8) + s.val % 8, by omega⟩

/-- The square seen from side `c`: the pawns of `c` move towards rank 7. -/
def side : Color → Sq → Sq
  | .white, s => s
  | .black, s => flipR s

inductive PTy | kO | kD | bO | rD | pO | prO | prD | ep
  deriving DecidableEq, Repr

structure Pat where
  ty : PTy
  x : Sq
  y : Sq
  deriving DecidableEq, Repr

/-- The direction of a rank or file. -/
def isO (d : Int × Int) : Bool := d.1 == 0 || d.2 == 0

/-- Some square strictly before step `n` satisfies `q`. -/
def srcs (n : Int) (q : Int → Bool) : Bool := dists.any fun j => decide (j < n) && q j

def gd (t : Bool) (q : Pat) : Option Pat := if t then some q else none

def patN (K : Sq) (d : Int × Int) (n : Int) (x : Sq) : List Pat :=
  knightDirs.filterMap fun e => (shift K e).bind fun y =>
    gd (srcs n fun j => (e.1 - j * d.1).natAbs * (e.2 - j * d.2).natAbs == 2)
      ⟨if isO d then .kO else .kD, x, y⟩

def patBR (K : Sq) (d : Int × Int) (n : Int) (x : Sq) : List Pat :=
  kingDirs.flatMap fun e => dists.filterMap fun m => (shift K (m * e.1, m * e.2)).bind fun y =>
    gd (isO e != isO d && srcs n fun j =>
        if isO d then (m * e.1 - j * d.1).natAbs == (m * e.2 - j * d.2).natAbs
        else m * e.1 == j * d.1 || m * e.2 == j * d.2)
      ⟨if isO d then .bO else .rD, x, y⟩

def patP (K : Sq) (d : Int × Int) (n : Int) (x : Sq) : List Pat :=
  [((1 : Int), (-1 : Int)), (-1, -1)].filterMap fun e => (shift K e).bind fun y =>
    gd (d == (0, -1) && decide (2 < n)) ⟨.pO, x, y⟩

/-- `y` is a knight's move from `K`, or on a line of `K` other than `d`. -/
def vis (K : Sq) (d : Int × Int) (y : Sq) : Bool :=
  (knightDirs.any fun e => shift K e == some y) ||
  kingDirs.any fun e => e != d && dists.any fun m => shift K (m * e.1, m * e.2) == some y

def patPr (K : Sq) (d : Int × Int) (n : Int) (x : Sq) : List Pat :=
  [(0 : Int), 1, 2, 3, 4, 5, 6, 7].filterMap fun f => (mkSq f 7).bind fun y =>
    gd ((srcs n fun j => (rank K : Int) + j * d.2 == 6 &&
        decide ((f - (file K + j * d.1)).natAbs ≤ 1)) && vis K d y)
      ⟨if isO d then .prO else .prD, x, y⟩

def patEp (K : Sq) (d : Int × Int) (_n : Int) (x : Sq) : List Pat :=
  [(1 : Int), -1].flatMap fun u => dists.filterMap fun m => (shift K (m * u, m * d.2)).bind fun y =>
    gd (d.1 == 0 && (rank K : Int) + d.2 == 4 && decide (2 ≤ m)) ⟨.ep, x, y⟩

/-- All patterns for a king on `K`. -/
def allPats (K : Sq) : List Pat :=
  kingDirs.flatMap fun d => dists.flatMap fun n =>
    match shift K (n * d.1, n * d.2) with
    | none => []
    | some x => if 2 ≤ n then
        patN K d n x ++ (patBR K d n x ++ (patP K d n x ++ (patPr K d n x ++ patEp K d n x))) else []

/-- The squares strictly between `K` and `x`, if they are on a common line. -/
def betw (K x : Sq) : List Sq :=
  kingDirs.flatMap fun d => dists.flatMap fun m =>
    if shift K (m * d.1, m * d.2) == some x then
      (dists.filter fun j => decide (j < m)).filterMap fun j => shift K (j * d.1, j * d.2)
    else []

/-- Kinds of men that attack `K` from `y`, pawns and kings excepted. -/
def kindsAt (K y : Sq) : List Kind :=
  if file K = file y ∨ rank K = rank y then [.rook, .queen]
  else if ((file K : Int) - file y).natAbs = ((rank K : Int) - rank y).natAbs then [.bishop, .queen]
  else [.knight]

namespace Pat

def empty (K : Sq) (q : Pat) : List Sq := betw K q.x ++ betw K q.y

def kx (q : Pat) : List Kind :=
  match q.ty with
  | .kO | .bO | .pO | .prO | .ep => [.rook, .queen]
  | .kD | .rD | .prD => [.bishop, .queen]

def ky (K : Sq) (q : Pat) : List Kind :=
  match q.ty with
  | .kO | .kD => [.knight]
  | .bO => [.bishop]
  | .rD => [.rook]
  | .pO => [.pawn]
  | .prO | .prD => kindsAt K q.y
  | .ep => [.bishop, .queen]

/-- Sliders at distance at most `DK`; knights and pawns are always counted. -/
def near (DK : Nat) (K : Sq) (q : Pat) : Bool :=
  decide (distK K q.x ≤ DK) && (q.ky K == [.knight] || q.ky K == [.pawn] || decide (distK K q.y ≤ DK))

/-- The board shows the pattern: men of color `c`, king on `k`. -/
def fits (b : Board) (c : Color) (k : Sq) (q : Pat) : Bool :=
  (q.empty (side c k)).all (fun s => b (side c s) == none) &&
  q.kx.any (fun kd => b (side c q.x) == some ⟨c, kd⟩) &&
  (q.ky (side c k)).any (fun kd => b (side c q.y) == some ⟨c, kd⟩)

end Pat

/-- The patterns with sliders at distance at most `DK`. -/
def pats (DK : Nat) (K : Sq) : List Pat := (allPats K).filter (Pat.near DK K)

/-- Checkers, without sliders further away than `DK`. -/
def nearCheckers (DK : Nat) (b : Board) (c : Color) (k : Sq) : List Sq :=
  (checkers b c k).filter (within b DK k)

/-- At most one checker. -/
def oneCheck (DK : Nat) (b : Board) (c : Color) (k : Sq) : Bool :=
  decide ((nearCheckers DK b c k).length ≤ 1)

/-- One of the patterns, and its two men are the only checkers. -/
def patCheck (DK : Nat) (b : Board) (c : Color) (k : Sq) : Bool :=
  (pats DK (side c k)).any fun q => q.fits b c k &&
    (nearCheckers DK b c k == [side c q.x, side c q.y] ||
     nearCheckers DK b c k == [side c q.y, side c q.x])

/-- The exact rule for checks. -/
def ExactCheck (DK : Nat) (p : Position) : Prop :=
  atKing p (fun k => oneCheck DK p.board p.turn.opp k || patCheck DK p.board p.turn.opp k) = true

instance (n : Nat) (p : Position) : Decidable (ExactCheck n p) := inferInstanceAs (Decidable (_ = _))

end Chess.DC
