import ChessBound.Inv
/-!
# Condition K: pawn columns and captures

The pawns of a file, read from rank 1 to rank 8, form its *column*. At the start every column is
white, black. A pawn changes its file only by a capture, to a neighbouring file. For each boundary
between two files we remember which pawns crossed it: none, exactly one (its color and direction),
or two or more (`Edge`). `X w l r` is the least number of pawns captured by pieces on a file whose
column became `w`, if exactly the crossings `l` (left boundary) and `r` (right boundary) occurred;
it is 0 if one of them is `many`, and 99 if this is impossible.

`KInv p` says that crossings exist whose total cost, together with the men still on the board, is
at most 32. It is a necessary condition for reachability (`reachable_kinv` in `KInvariant.lean`).
The table `X` is only data: the proof uses that it does not grow under the steps in
`KInvLocal.lean`, not that it is minimal.
-/

namespace Chess

/-- Color of a pawn. -/
def pawnColor : Option Piece → Option Color
  | some ⟨c, .pawn⟩ => some c
  | _ => none

/-- The pawns of a file from rank 1 upwards. -/
def column (b : Board) (f : Fin 8) : List Color := (fileCells b f).filterMap pawnColor

/-- Pawns that crossed the boundary between two neighbouring files. -/
inductive Edge
  | none
  /-- exactly one pawn, of color `c`, to the right or to the left -/
  | one (c : Color) (right : Bool)
  | many
  deriving DecidableEq, Repr

namespace Edge

def cost : Edge → Nat
  | .none => 0
  | .one _ _ => 1
  | .many => 2

/-- One more crossing. -/
def add (e : Edge) (c : Color) (right : Bool) : Edge :=
  match e with
  | .none => .one c right
  | _ => .many

def ix : Edge → Nat
  | .none => 0
  | .one .white true => 1
  | .one .white false => 2
  | .one .black true => 3
  | .one .black false => 4
  | .many => 5

def all : List Edge := [.none, .one .white true, .one .white false, .one .black true,
  .one .black false, .many]

theorem mem_all (e : Edge) : e ∈ all := by
  cases e with
  | one c r => cases c <;> cases r <;> decide
  | _ => decide

end Edge

def Color.bit : Color → Nat | .white => 1 | .black => 0

/-- Binary code of a column with a leading 1. -/
def wcode (w : List Color) : Nat := w.foldl (fun n c => 2 * n + c.bit) 1

/-- Classes (0 to 14) of the codes below 128, four bits each. -/
def clsTab : Nat :=
  0xdddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddccecee7dee7d7ddcbb9a98765432100

/-- Columns of the same class have the same table entries. -/
def ccls (n : Nat) : Nat := (clsTab >>> (4 * n)) % 16

/-- Entries for class, left and right boundary, two bits each; 3 stands for "impossible". -/
def XTab : Nat :=
  0x3ff3cf3ff0ff3ff0003ff3ff3ff3ff3ff0003ff3ff3ff3cf3ff0003ff3cf3ff0cc3cf0003ff3cf3ff0df3ff0003ff0cc3ff0ff0ff0003ff1cf3ff0ff3ff0003ff0ff3ff3ff3ff0003cf3cf3ff00c3cf0000ff00c3cf0c00cc0000ff10d3cf0d11df0003ff0c00ff0ff0ff0000cc10d3cf00010d0000ff0000cc0d10d10000c000000c000001

def XC (k l r : Nat) : Nat :=
  let d := (XTab >>> (2 * (36 * k + (6 * l + r)))) % 4
  if d = 3 then 99 else d

/-- Pawns captured by pieces on one file. -/
def X (w : List Color) (l r : Edge) : Nat := XC (ccls (wcode w)) l.ix r.ix

/-- Cost of a file; the crossings of its right boundary are charged here. -/
def kcost (w : List Color) (l r : Edge) : Nat := X w l r + r.cost

/-- `n` captures suffice for the columns `w`. -/
def KCol (w : Fin 8 → List Color) (n : Nat) : Prop :=
  ∃ e : Nat → Edge, e 0 = .none ∧ e 8 = .none ∧
    ((List.finRange 8).map fun i => kcost (w i) (e i.val) (e (i.val + 1))).sum ≤ n

/-- Condition K. -/
def KInv (p : Position) : Prop := ∃ n, men p.board + n = 32 ∧ KCol (column p.board) n

/-! ## Evaluation -/

/-- Least cost of the remaining files for each crossing of the left boundary (99: impossible). -/
def kvec : List (List Color) → List Nat
  | [] => Edge.all.map fun e => if e = .none then 0 else 99
  | w :: ws =>
    let v := kvec ws
    Edge.all.map fun l => (Edge.all.map fun r => kcost w l r + v.getD r.ix 99).foldl min 99

/-- Least number of captures for the pawn columns of a board (99 or more: impossible). -/
def k1 (b : Board) : Nat := (kvec ((List.finRange 8).map (column b))).getD 0 99

end Chess
