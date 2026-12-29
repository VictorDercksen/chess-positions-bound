import ChessBound.R5TableClass
import ChessBound.R5Card
import ChessBound.R6Const
import ChessBound.CheckPat
/-!
# Interface between the evaluation and the table of constants

`M` = side that has just moved, king of type `tm`; `D` = side to move, king of type `td`. A shape gives the list `l` of its officers with
their classes at both kings (`Of`: class at `M`'s king, class at `D`'s king, color of the square), the numbers `a`, `b` of pawns of `M` and
`D` and the number `f` of facing pairs.

* The TABLE side proves `TableS1` and `TableS2`. These are statements about lists; no board occurs.
* The EVALUATION side proves that the shapes of the boards satisfy the hypotheses (`Few6`, `Col6`, `MkOK`) with the classes `mcls` and
  `dcl6 DK` (for `TableS2`: `mcls` and `dcls`), and it evaluates the sum of the right sides over all shapes.

Differences to `TableOK2`: the class at `D`'s king follows the lines to distance `DK` (nothing in the statements depends on `DK`), so an
orthogonal square may have any color; weights and limits depend on the types of the squares of the kings; bad shapes are included.
-/

namespace Chess.R6
open Count R5 T

/-! ## Types of squares, limits, weights -/

/-- Type of a square: 0 corner, 1 beside a corner on the edge, 2 other edge, 3 corner of the second ring, 4 rest of the second ring, 5 inside. -/
def ktyp (f r : Nat) : Nat :=
  let x := min f (7 - f)
  let y := min r (7 - r)
  match min x y, max x y with
  | 0, 0 => 0 | 0, 1 => 1 | 0, _ => 2 | 1, 1 => 3 | 1, _ => 4 | _, _ => 5

/-- Largest number of officers of a class at a king of type `t`. -/
def lim6 (t : Nat) (c : Fl) : Nat :=
  match c with
  | .n => 30 | .o => [2, 3, 3, 4, 4, 4].getD t 0 | .g => [1, 2, 2, 4, 4, 4].getD t 0 | .h => [2, 3, 4, 4, 6, 8].getD t 0

/-- What the geometry says about the numbers of the classes. -/
structure Few6 (tm td : Nat) (l : List Of) : Prop where
  m : ∀ c, c ≠ .n → l.countP (fun x => x.m = c) ≤ lim6 tm c
  d : ∀ c, c ≠ .n → l.countP (fun x => x.d = c) ≤ lim6 td c

/-- Colors: a knight's move from `M`'s king all squares have one color; `c` is the color of the square of `D`'s king. -/
structure Col6 (c : Bool) (l : List Of) : Prop where
  m : ∃ c', ColM c' l
  d : ∀ x ∈ l, (x.d = .g → x.dark = c) ∧ (x.d = .h → x.dark = !c)

/-- Weight of a class at `M`'s king, times 8. -/
def wM : Fl → Nat | .n => 8 | .h => 7 | _ => 6

/-- Weight of a class at `D`'s king of type `td`, times 1000, for shapes with at most one checker. -/
def wD (td : Nat) : Fl → Nat
  | .n => 1000 | .h => [960, 945, 945, 930, 923, 930].getD td 0 | _ => [920, 905, 890, 875, 860, 860].getD td 0

/-- The same, times 64, for shapes with two marked checkers (only neighbouring squares count as lines). -/
def wD2 : Fl → Nat | .n => 64 | .h => 56 | _ => 49

def wt6 (td : Nat) (l : List Of) : Nat := (l.map fun x => wM x.m * wD td x.d).prod
def wt62 (l : List Of) : Nat := (l.map fun x => wM x.m * wD2 x.d).prod

/-! ## Constants -/

/-- Constant for `n` officers; the machine is chosen by the type of `D`'s king. -/
def c6 (td n a b f : Nat) : Nat := ((((if td < 3 then cTE else cTI).getD n []).getD a []).getD b []).getD f 0

/-- Group of the type of `M`'s king. -/
def grp6 (tm : Nat) : Nat := if tm = 0 then 0 else if tm < 3 then 1 else 2

/-- Factors, times `2 ^ 20`. -/
def fac6 (tm td n : Nat) : Nat := ((fT6.getD (grp6 tm) []).getD td []).getD n 0
def mfac6 (tm td n : Nat) : Nat := ((mT6.getD (grp6 tm) []).getD td []).getD n 0

/-! ## Bad shapes -/

/-- Officers with a class at both kings, officers without a class. -/
def dbl6 (l : List Of) : Nat := l.countP fun x => decide (x.m ≠ .n) && decide (x.d ≠ .n)
def fre6 (l : List Of) : Nat := l.countP fun x => decide (x.m = .n) && decide (x.d = .n)

/-- Correction: 0 for good shapes, `2 ^ e` if there are `e ≥ 1` more doubly classified officers than free ones. -/
def bad6 (l : List Of) : Nat := if dbl6 l ≤ fre6 l then 0 else 2 ^ (dbl6 l - fre6 l)

/-! ## At most one checker -/

/-- TABLE SIDE, S1. `NN` is the number of ways to choose the kinds (`R5Geo`): no man of `D` attacks `M`'s king, at most one officer of `M`
stands on a class of `D`'s king and attacks along it, limits of `Inv`. -/
def TableS1 : Prop := ∀ tm < 6, ∀ td < 6, ∀ (l : List Of) (c : Bool) (a b f : Nat), Few6 tm td l → Col6 c l →
  l.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN a b f l * 32 * 2 ^ 20 * 8000 ^ l.length ≤ fac6 tm td l.length * c6 td l.length a b f * wt6 td l * (32 + 3 * bad6 l)

/-! ## Two checkers of a pattern -/

/-- A marked man of `M`: its possible kinds, color of its square. Marked men have no weight. -/
abbrev Mark := List Kind × Bool

/-- Colors of marked squares with these kinds; `c` is the color of the square of `D`'s king. -/
def mkCol (c : Bool) (m : Mark) : Prop :=
  m.1 = [.rook, .queen] ∨ m.1 = [.rook] ∨ ((m.1 = [.bishop, .queen] ∨ m.1 = [.bishop]) ∧ m.2 = c) ∨ (m.1 = [.knight] ∧ m.2 = !c)

/-- The marked officers for a type of pattern, `x` first (`Pat.kx`, `Pat.ky`). A checking pawn is not in the list, it is one of the `a` pawns. -/
def tyKs : DC.PTy → List (List (List Kind))
  | .kO => [[[.rook, .queen], [.knight]]]
  | .kD => [[[.bishop, .queen], [.knight]]]
  | .bO => [[[.rook, .queen], [.bishop]]]
  | .rD => [[[.bishop, .queen], [.rook]]]
  | .pO => [[[.rook, .queen]]]
  | .prO => [.rook, .bishop, .knight].map fun k => [[.rook, .queen], if k = .knight then [k] else [k, .queen]]
  | .prD => [.rook, .bishop, .knight].map fun k => [[.bishop, .queen], if k = .knight then [k] else [k, .queen]]
  | .ep => [[[.rook, .queen], [.bishop, .queen]]]

structure MkOK (ty : DC.PTy) (c : Bool) (mk : List Mark) : Prop where
  k : mk.map (·.1) ∈ tyKs ty
  c : ∀ m ∈ mk, mkCol c m

/-- Conditions on the chosen pieces of all officers `z`, marked ones with class `n` at both kings: no attack on either king by a man that is
not marked, limits of `Inv`. -/
def okZ (a b f : Nat) (z : List (Of × Piece)) : Bool :=
  z.all (fun y => !(decide (y.2.color = .black) && hits y.1.m y.2.kind)) &&
  z.all (fun y => !(decide (y.2.color = .white) && hits y.1.d y.2.kind)) &&
  Nat.ble (a + exL .white z) 8 && Nat.ble (b + exL .black z) 8 &&
  Nat.ble (2 + 2 * a + 2 * b + z.length + (exL .white z + exL .black z)) (40 + f)

/-- Number of ways to choose the pieces of the other officers `l` and of the marked ones. -/
def NN2 (a b f : Nat) (l : List Of) (mk : List Mark) : Nat :=
  S (pi (l.map fun _ => Lt)) fun τ => S (pi (mk.map (·.1))) fun κ =>
    if okZ a b f (l.zip τ ++ (mk.zip κ).map fun y => (⟨.n, .n, y.1.2⟩, ⟨.white, y.2⟩)) then 1 else 0

/-- Factor of a type of pattern, times 100. -/
def rT : DC.PTy → Nat
  | .kO => 100 | .kD => 103 | .bO => 122 | .rD => 101 | .pO => 740 | .prO => 182 | .prD => 186 | .ep => 182

/-- TABLE SIDE, S2. `l` are the officers without the marked ones, `n` counts all. -/
def TableS2 : Prop := ∀ tm < 6, ∀ td < 6, ∀ (ty : DC.PTy) (l : List Of) (mk : List Mark) (c : Bool) (a b f : Nat),
  Few6 tm td l → Col6 c l → MkOK ty c mk → l.length + mk.length + a + b ≤ 30 → a ≤ 8 → b ≤ 8 → f ≤ a → f ≤ b →
  NN2 a b f l mk * 16 * 100 * 2 ^ 20 * 512 ^ l.length ≤
    mfac6 tm td (l.length + mk.length) * c6 td (l.length + mk.length) a b f * rT ty * wt62 l * (16 + 3 * bad6 l)

/-! ## The classes of the squares (evaluation side) -/

/-- Class at `D`'s king, at most one checker: first man on a line at distance at most `DK`, or a knight's move away. -/
def dcl6 (DK : Nat) (u : Nat → Nat → Sh) (df dr f r : Nat) : Fl :=
  match mcls u df dr f r with
  | .h => .h
  | x => if max (absd f df) (absd r dr) ≤ DK then x else .n

/-- The officers of a shape with their classes, at most one checker. -/
def ofl6 (DK : Nat) (u : Nat → Nat → Sh) (F R df dr : Nat) : List Of :=
  (opos u).map fun p => ⟨mcls u F R p.1 p.2, dcl6 DK u df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩

/-- The officers that are not marked, two checkers of a pattern: as in `R5`, only neighbouring squares are lines of `D`'s king. -/
def ofl62 (u : Nat → Nat → Sh) (F R df dr : Nat) (mks : List (Nat × Nat)) : List Of :=
  ((opos u).filter fun p => decide (p ∉ mks)).map fun p => ⟨mcls u F R p.1 p.2, dcls df dr p.1 p.2, (p.1 + p.2) % 2 == 0⟩

end Chess.R6
