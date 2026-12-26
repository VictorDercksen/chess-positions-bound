import ChessBound.Rules
/-!
# The invariant

`Inv p` is a decidable necessary condition for reachability. `Reachable p → Inv p` is
proved in `Invariant.lean`; the number of positions satisfying (a weakening of) `Inv` is
bounded in `Count`.

The conditions are not new. The limit on promotions per capture and its link to opposed pawns
(`facing`, `budget`) go back at least to Chinchalkar (1996) and were refined by Tromp (2021).
See "Prior work and credits" in the README.
-/

namespace Chess

def cnt (f : Sq → Bool) : Nat := allSq.countP f

def num (b : Board) (c : Color) (k : Kind) : Nat := cnt fun s => b s == some ⟨c, k⟩

def isDark (s : Sq) : Bool := (file s + rank s) % 2 == 0

def bishopsOn (b : Board) (c : Color) (dark : Bool) : Nat :=
  cnt fun s => b s == some ⟨c, .bishop⟩ && isDark s == dark

/-- Men that must have come from promotions. Natural subtraction truncates at 0. -/
def excess (b : Board) (c : Color) : Nat :=
  (num b c .queen - 1) + (num b c .rook - 2) + (num b c .knight - 2) +
  (bishopsOn b c true - 1) + (bishopsOn b c false - 1)

def men (b : Board) : Nat := cnt fun s => (b s).isSome

/-- Scan a file from rank 1 upward; the state is (unmatched white pawns, matched pairs). -/
def faceStep : Nat × Nat → Option Piece → Nat × Nat
  | (w, m), some ⟨.white, .pawn⟩ => (w + 1, m)
  | (w + 1, m), some ⟨.black, .pawn⟩ => (w, m + 1)
  | st, _ => st

def fileCells (b : Board) (f : Fin 8) : List (Option Piece) :=
  (List.finRange 8).map fun r => b ⟨8 * r.val + f.val, by omega⟩

/-- Largest number of disjoint pairs (white pawn, black pawn further up the same file). -/
def facingOn (b : Board) (f : Fin 8) : Nat := ((fileCells b f).foldl faceStep (0, 0)).2

def facing (b : Board) : Nat := ((List.finRange 8).map (facingOn b)).sum

/-- The placement part of the invariant. -/
structure BoardInv (b : Board) : Prop where
  whiteKing : num b .white .king = 1
  blackKing : num b .black .king = 1
  whitePawns : num b .white .pawn + excess b .white ≤ 8
  blackPawns : num b .black .pawn + excess b .black ≤ 8
  /-- Each capture frees a bounded number of pawns to promote. -/
  budget : men b + num b .white .pawn + excess b .white + num b .black .pawn + excess b .black
    ≤ 40 + facing b
  pawnRanks : ∀ s c, b s = some ⟨c, .pawn⟩ → 1 ≤ rank s ∧ rank s ≤ 6

/-- Castling rights require king and rook at home. -/
structure CastlingInv (p : Position) : Prop where
  wk : p.castling.wk = true →
    p.board 4 = some ⟨.white, .king⟩ ∧ p.board 7 = some ⟨.white, .rook⟩
  wq : p.castling.wq = true →
    p.board 4 = some ⟨.white, .king⟩ ∧ p.board 0 = some ⟨.white, .rook⟩
  bk : p.castling.bk = true →
    p.board 60 = some ⟨.black, .king⟩ ∧ p.board 63 = some ⟨.black, .rook⟩
  bq : p.castling.bq = true →
    p.board 60 = some ⟨.black, .king⟩ ∧ p.board 56 = some ⟨.black, .rook⟩

/-- If an en passant target `t` is set, the pawn that just advanced stands in front of it
(from the mover's side), its two previous squares are empty, and an enemy pawn is beside it. -/
def EpInv (p : Position) : Prop :=
  ∀ t, p.ep = some t →
    let c := p.turn.opp
    p.board t = none ∧
    ∃ home land side : Sq,
      rank home = pawnRank c ∧ shift home (0, fwd c) = some t ∧
      shift home (0, 2 * fwd c) = some land ∧
      p.board home = none ∧ p.board land = some ⟨c, .pawn⟩ ∧
      (shift land (1, 0) = some side ∨ shift land (-1, 0) = some side) ∧
      p.board side = some ⟨p.turn, .pawn⟩

structure Inv (p : Position) : Prop where
  board : BoardInv p.board
  safe : kingSafe p.board p.turn.opp = true
  castling : CastlingInv p
  ep : EpInv p

end Chess
