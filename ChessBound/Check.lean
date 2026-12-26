import ChessBound.Inv
/-!
# Conditions on the men that give check

In a position with side to move `D`, let `k` be the square of the king of `D`. A *checker* is an enemy
man that attacks `k`. The last move limits the possible sets of checkers:

* `NearCheck`: at most one checker stands on the 8 neighbours and 8 knight squares of `k`;
* `TwoCheck`: there are at most two checkers;
* `DoubleCheck DK`: if sliders further than `DK` from `k` are ignored, there is at most one checker,
  or there are two of a possible form (`okDouble`).

They are proved for reachable positions in `CheckNear.lean`, `CheckTwo.lean`, `CheckDouble.lean`.
-/

namespace Chess

/-- A man of color `c` stands on `x` and attacks `k`. -/
def atkFrom (b : Board) (c : Color) (k x : Sq) : Bool :=
  match b x with
  | none => false
  | some ⟨c', kd⟩ => c' == c &&
    match kd with
    | .knight => knightDirs.any fun d => shift k d == some x
    | .king => kingDirs.any fun d => shift k d == some x
    | .pawn => [((1 : Int), -fwd c), (-1, -fwd c)].any fun d => shift k d == some x
    | .rook => slideOk b rookDirs k x
    | .bishop => slideOk b bishopDirs k x
    | .queen => slideOk b kingDirs k x

/-- Squares from which men of color `c` attack `k`. -/
def checkers (b : Board) (c : Color) (k : Sq) : List Sq := allSq.filter (atkFrom b c k)

/-- `x` is a neighbour of `k` or a knight's move away. -/
def nearSq (k x : Sq) : Bool := (kingDirs ++ knightDirs).any fun d => shift k d == some x

/-- Test `q` for the square(s) of the king of the side to move. -/
def atKing (p : Position) (q : Sq → Bool) : Bool :=
  allSq.all fun k => p.board k != some ⟨p.turn, .king⟩ || q k

/-- At most one checker beside the king or a knight's move away. -/
def NearCheck (p : Position) : Prop :=
  atKing p (fun k => decide ((checkers p.board p.turn.opp k).countP (nearSq k) ≤ 1)) = true

/-- At most two checkers. -/
def TwoCheck (p : Position) : Prop :=
  atKing p (fun k => decide ((checkers p.board p.turn.opp k).length ≤ 2)) = true

/-! ## Possible double checks -/

/-- A checker seen from the king: `dx`, `dy` is the offset of a knight or pawn, or the direction of
a line; ranks are counted in the direction in which the pawns of the attacking side advance. `far`:
the distance on the line is at least 2. -/
structure Item where
  (dx dy : Int)
  far : Bool
  kind : Kind
  deriving DecidableEq, Repr

namespace Item

def line (i : Item) : Bool := i.kind != .knight && i.kind != .pawn
def orth (i : Item) : Bool := i.dx == 0 || i.dy == 0

end Item

/-- File and rank are on the board. -/
def onB (f r : Int) : Bool := decide (0 ≤ f ∧ f < 8 ∧ 0 ≤ r ∧ r < 8)

def dists : List Int := [1, 2, 3, 4, 5, 6, 7]

/-- `x` is discovered by a move (not en passant) that brings `y` to its square. King on file `f`,
rank `r` (seen from the attacking side). The distance of a far `y` is relaxed to 2. -/
def okXY (f r : Int) (x y : Item) : Bool :=
  x.line && x.far &&
  match y.kind with
  | .pawn => x.dx == 0 && x.dy == -1
  | .knight => dists.any fun j => onB (f + (j + 1) * x.dx) (r + (j + 1) * x.dy) &&
      (((j * x.dx - y.dx).natAbs * (j * x.dy - y.dy).natAbs == 2) ||
       (r + j * x.dy == 6 && r + y.dy == 7 && decide ((j * x.dx - y.dx).natAbs ≤ 1)))
  | kd =>
    (dists.any fun j => onB (f + (j + 1) * x.dx) (r + (j + 1) * x.dy) && r + j * x.dy == 6 &&
      dists.any fun d => r + d * y.dy == 7 && decide ((d * y.dx - j * x.dx).natAbs ≤ 1) &&
        (decide (d = 1) == !y.far) && onB (f + d * y.dx) 7) ||
    let d : Int := if y.far then 2 else 1
    (kd == .bishop && x.orth && !y.orth && (x.dx == y.dx || x.dy == y.dy) &&
      onB (f + (2 * d + 1) * x.dx) (r + (2 * d + 1) * x.dy)) ||
    (kd == .rook && !x.orth && y.orth && (x.dx == y.dx || x.dy == y.dy) &&
      onB (f + (d + 1) * x.dx) (r + (d + 1) * x.dy))

/-- Both are discovered by a capture en passant. -/
def okEP (r : Int) (x y : Item) : Bool :=
  x.line && y.line && x.far && y.far && (4 - r == 1 || 4 - r == -1) &&
  x.dy == 4 - r && y.dy == 4 - r && (x.dx - y.dx).natAbs == 1

def okDouble (f r : Int) (x y : Item) : Bool := okXY f r x y || okXY f r y x || okEP r x y

/-- Distance on a line. -/
def distK (k x : Sq) : Nat := max ((file x : Int) - file k).natAbs ((rank x : Int) - rank k).natAbs

/-- The man of kind `kd` on `x` seen from `k`; `c` is its color. -/
def itemOf (c : Color) (k x : Sq) (kd : Kind) : Item :=
  let dx : Int := file x - file k
  let dy : Int := fwd c * (rank x - rank k)
  if kd = .knight ∨ kd = .pawn then ⟨dx, dy, false, kd⟩
  else ⟨dx.sign, dy.sign, decide (2 ≤ distK k x), kd⟩

/-- Rank seen from side `c`. -/
def rankOf (c : Color) (k : Sq) : Int := match c with | .white => rank k | .black => 7 - rank k

/-- The checkers on `x` and `y` form a possible double check. -/
def okPair (b : Board) (c : Color) (k x y : Sq) : Bool :=
  match b x, b y with
  | some p, some q => okDouble (file k) (rankOf c k) (itemOf c k x p.kind) (itemOf c k y q.kind)
  | _, _ => false

/-- A checker that is not a slider further away than `DK`. -/
def within (b : Board) (DK : Nat) (k x : Sq) : Bool :=
  match b x with
  | some p => p.kind == .knight || p.kind == .pawn || decide (distK k x ≤ DK)
  | none => false

/-- Condition C(DK). -/
def DoubleCheck (DK : Nat) (p : Position) : Prop :=
  atKing p (fun k => match (checkers p.board p.turn.opp k).filter (within p.board DK k) with
    | [] => true
    | [_] => true
    | [x, y] => okPair p.board p.turn.opp k x y
    | _ => false) = true

instance (p : Position) : Decidable (NearCheck p) := inferInstanceAs (Decidable (_ = _))
instance (p : Position) : Decidable (TwoCheck p) := inferInstanceAs (Decidable (_ = _))
instance (n : Nat) (p : Position) : Decidable (DoubleCheck n p) := inferInstanceAs (Decidable (_ = _))

end Chess
