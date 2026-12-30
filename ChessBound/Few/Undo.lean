import ChessBound.Few.Masks
import ChessBound.LowTempo

/-! Over-approximate predecessor boards. For a move from s to d, every
blocker on the original board was either on a surviving square or on s.
A capture may have had a blocker at d. -/
namespace Chess.Few.Three

def wall (w b p s : Sq) : Board := fun i =>
  if i == w || i == b || i == p || i == s then Low.full i else none

def couldSlide (c : Color) (k : Kind) (w b p a : Sq) : Bool :=
  a != w && a != b && a != p && check (wall w b w b) c k a p

def ownerUndo (l : Layer) (w b : Sq) : Bool :=
  !l.right && (
    (allSq.any fun s => step s w && far s b && s != l.p &&
      !check (wall w b l.p s) l.c l.k b l.p) ||
    (l.k != .pawn && allSq.any fun s => couldSlide l.c l.k w b l.p s &&
      !check (wall w b l.p s) l.c l.k b s) ||
    (l.k == .pawn && rank l.p != pawnRank l.c) ||
    (rank l.p == lastRank l.c && allSq.any fun s => step s l.p &&
      rank s != rank l.p && s != w && s != b && !check Low.full l.c .pawn b s) ||
    (l.k == .rook && (file l.p == 3 || file l.p == 5)))

/-- An adjacent bishop check at the old king square forces an earlier
bishop arrival, possibly by promotion. -/
def defUndo (l : Layer) (w b : Sq) : Bool :=
  allSq.any fun s => step s b && far w s && s != l.p &&
    (l.k != .bishop || rank l.p == lastRank l.c || !check Low.full l.c .bishop s l.p ||
      allSq.any (couldSlide l.c .bishop w s l.p))

end Chess.Few.Three
