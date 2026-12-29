/-!
# The rules of chess

This file is the trusted specification: it defines positions, legal moves and
reachability. It is executable, and `Perft.lean` checks it against known perft counts.

Squares are numbered `8 * rank + file`, so a1 = 0, h1 = 7, a8 = 56, h8 = 63.
-/

namespace Chess

inductive Color | white | black
  deriving DecidableEq, Repr

inductive Kind | pawn | knight | bishop | rook | queen | king
  deriving DecidableEq, Repr

structure Piece where
  color : Color
  kind : Kind
  deriving DecidableEq, Repr

abbrev Sq := Fin 64
abbrev Board := Sq → Option Piece

def Color.opp : Color → Color
  | .white => .black
  | .black => .white

def file (s : Sq) : Nat := s.val % 8
def rank (s : Sq) : Nat := s.val / 8

def allSq : List Sq := List.finRange 64

/-- The square with the given file and rank, if it is on the board. -/
def mkSq (f r : Int) : Option Sq :=
  if h : 0 ≤ f ∧ f < 8 ∧ 0 ≤ r ∧ r < 8 then
    some ⟨(8 * r + f).toNat, by omega⟩
  else none

/-- The square displaced from `s` by `d = (files, ranks)`. -/
def shift (s : Sq) (d : Int × Int) : Option Sq :=
  mkSq (file s + d.1) (rank s + d.2)

def rookDirs : List (Int × Int) := [(1,0), (-1,0), (0,1), (0,-1)]
def bishopDirs : List (Int × Int) := [(1,1), (1,-1), (-1,1), (-1,-1)]
def kingDirs : List (Int × Int) := rookDirs ++ bishopDirs
def knightDirs : List (Int × Int) :=
  [(1,2), (2,1), (-1,2), (-2,1), (1,-2), (2,-1), (-1,-2), (-2,-1)]

/-- Squares met when walking from `s` in direction `d`, nearest first. -/
def ray (s : Sq) (d : Int × Int) : List Sq :=
  [1, 2, 3, 4, 5, 6, 7].filterMap fun k : Int => shift s (k * d.1, k * d.2)

/-- The first occupied square on a list, if any. -/
def firstMan (b : Board) (l : List Sq) : Option Piece := l.findSome? b

/-- Rank direction in which a color's pawns advance. -/
def fwd : Color → Int
  | .white => 1
  | .black => -1

/-- Is square `t` attacked by a man of color `c`? -/
def attacked (b : Board) (c : Color) (t : Sq) : Bool :=
  let has (ds : List (Int × Int)) (k : Kind) :=
    ds.any fun d => (shift t d).any fun s => b s == some ⟨c, k⟩
  let slides (ds : List (Int × Int)) (k : Kind) :=
    ds.any fun d =>
      let m := firstMan b (ray t d)
      m == some ⟨c, k⟩ || m == some ⟨c, .queen⟩
  has knightDirs .knight || has kingDirs .king ||
  has [(1, -fwd c), (-1, -fwd c)] .pawn ||
  slides rookDirs .rook || slides bishopDirs .bishop

/-- No king of color `c` stands on a square attacked by the other side. -/
def kingSafe (b : Board) (c : Color) : Bool :=
  allSq.all fun s => b s != some ⟨c, .king⟩ || !attacked b c.opp s

structure Castling where
  wk : Bool
  wq : Bool
  bk : Bool
  bq : Bool
  deriving DecidableEq, Repr

/-- A position: placement, side to move, castling rights, and the en passant target
square. The target is recorded only when an enemy pawn stands beside the pawn that
has just advanced two squares, so that a capture is geometrically possible. -/
structure Position where
  board : Board
  turn : Color
  castling : Castling
  ep : Option Sq

structure Move where
  src : Sq
  dst : Sq
  promo : Option Kind
  deriving DecidableEq, Repr

def homeRank : Color → Nat | .white => 0 | .black => 7
def pawnRank : Color → Nat | .white => 1 | .black => 6
def lastRank : Color → Nat | .white => 7 | .black => 0

def isPromo : Option Kind → Bool
  | some .knight | some .bishop | some .rook | some .queen => true
  | _ => false

def Castling.kingside (r : Castling) : Color → Bool | .white => r.wk | .black => r.bk
def Castling.queenside (r : Castling) : Color → Bool | .white => r.wq | .black => r.bq

/-- `dst` lies on a ray from `src` in one of the directions, with all squares between empty. -/
def slideOk (b : Board) (ds : List (Int × Int)) (src dst : Sq) : Bool :=
  ds.any fun d =>
    let r := ray src d
    r.contains dst && (r.takeWhile (· != dst)).all fun s => b s == none

def isEmptyAt (b : Board) (f r : Nat) : Bool :=
  (mkSq f r).any fun s => b s == none

def safeAt (b : Board) (c : Color) (f r : Nat) : Bool :=
  (mkSq f r).any fun s => !attacked b c.opp s

def isCastle (p : Position) (m : Move) : Bool :=
  let c := p.turn
  let h := homeRank c
  rank m.src == h && file m.src == 4 && rank m.dst == h &&
  ((file m.dst == 6 && p.castling.kingside c &&
      isEmptyAt p.board 5 h && isEmptyAt p.board 6 h &&
      safeAt p.board c 4 h && safeAt p.board c 5 h) ||
   (file m.dst == 2 && p.castling.queenside c &&
      isEmptyAt p.board 1 h && isEmptyAt p.board 2 h && isEmptyAt p.board 3 h &&
      safeAt p.board c 4 h && safeAt p.board c 3 h))

def pawnOk (p : Position) (m : Move) : Bool :=
  let c := p.turn
  let b := p.board
  (if rank m.dst == lastRank c then isPromo m.promo else m.promo == none) &&
  ((shift m.src (0, fwd c) == some m.dst && b m.dst == none) ||
   (rank m.src == pawnRank c && shift m.src (0, 2 * fwd c) == some m.dst &&
      b m.dst == none && (shift m.src (0, fwd c)).any fun s => b s == none) ||
   ((shift m.src (1, fwd c) == some m.dst || shift m.src (-1, fwd c) == some m.dst) &&
      ((b m.dst).any (fun q => q.color == c.opp) || p.ep == some m.dst)))

/-- Legal except that the mover's king may be left attacked. -/
def pseudoLegal (p : Position) (m : Move) : Bool :=
  match p.board m.src with
  | none => false
  | some ⟨c, k⟩ =>
    c == p.turn && !((p.board m.dst).any fun q => q.color == c) &&
    match k with
    | .pawn => pawnOk p m
    | .knight => m.promo == none && knightDirs.any fun d => shift m.src d == some m.dst
    | .bishop => m.promo == none && slideOk p.board bishopDirs m.src m.dst
    | .rook => m.promo == none && slideOk p.board rookDirs m.src m.dst
    | .queen => m.promo == none && slideOk p.board kingDirs m.src m.dst
    | .king => m.promo == none &&
        ((kingDirs.any fun d => shift m.src d == some m.dst) || isCastle p m)

def setSq (b : Board) (s : Sq) (v : Option Piece) : Board :=
  fun t => if t = s then v else b t

/-- The placement after a move that is assumed to be pseudo-legal. -/
def moveBoard (p : Position) (m : Move) : Board :=
  let b := p.board
  match b m.src with
  | none => b
  | some q =>
    let moved : Piece := match m.promo with
      | some k => ⟨q.color, k⟩
      | none => q
    let b1 := setSq (setSq b m.src none) m.dst (some moved)
    if q.kind == .pawn && file m.src != file m.dst && b m.dst == none then
      -- en passant: the captured pawn stands beside the source square
      match mkSq (file m.dst) (rank m.src) with
      | some s => setSq b1 s none
      | none => b1
    else if q.kind == .king && file m.src == 4 && file m.dst == 6 then
      match mkSq 7 (rank m.src), mkSq 5 (rank m.src) with
      | some r, some t => setSq (setSq b1 r none) t (some ⟨q.color, .rook⟩)
      | _, _ => b1
    else if q.kind == .king && file m.src == 4 && file m.dst == 2 then
      match mkSq 0 (rank m.src), mkSq 3 (rank m.src) with
      | some r, some t => setSq (setSq b1 r none) t (some ⟨q.color, .rook⟩)
      | _, _ => b1
    else b1

/-- A right survives while neither the king's nor the rook's home square is touched. -/
def newCastling (r : Castling) (m : Move) : Castling :=
  let touched (n : Nat) := m.src.val == n || m.dst.val == n
  { wk := r.wk && !touched 4 && !touched 7
    wq := r.wq && !touched 4 && !touched 0
    bk := r.bk && !touched 60 && !touched 63
    bq := r.bq && !touched 60 && !touched 56 }

def newEp (p : Position) (m : Move) : Option Sq :=
  if p.board m.src == some ⟨p.turn, .pawn⟩ &&
      shift m.src (0, 2 * fwd p.turn) == some m.dst &&
      [((1 : Int), (0 : Int)), (-1, 0)].any (fun d => (shift m.dst d).any fun s =>
        p.board s == some ⟨p.turn.opp, .pawn⟩)
  then shift m.src (0, fwd p.turn) else none

def apply (p : Position) (m : Move) : Position :=
  { board := moveBoard p m
    turn := p.turn.opp
    castling := newCastling p.castling m
    ep := newEp p m }

def legal (p : Position) (m : Move) : Bool :=
  pseudoLegal p m && kingSafe (moveBoard p m) p.turn

def backRank : List Kind :=
  [.rook, .knight, .bishop, .queen, .king, .bishop, .knight, .rook]

def initialBoard : Board := fun s =>
  match rank s with
  | 0 => (backRank[file s]?).map (Piece.mk .white)
  | 1 => some ⟨.white, .pawn⟩
  | 6 => some ⟨.black, .pawn⟩
  | 7 => (backRank[file s]?).map (Piece.mk .black)
  | _ => none

def initial : Position :=
  { board := initialBoard, turn := .white, castling := ⟨true, true, true, true⟩, ep := none }

/-- Positions that occur in some sequence of legal moves from the initial position. -/
inductive Reachable : Position → Prop
  | start : Reachable initial
  | step {p : Position} {m : Move} : Reachable p → legal p m = true → False → Reachable (apply p m)

end Chess
