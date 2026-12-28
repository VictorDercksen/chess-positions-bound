import ChessBound.R7Shp
/-!
# The files of a board with a double check pattern

A pattern forces the contents of some squares: 3 empty, 1 a marked officer of `M`, 4 a marked pawn of `M` (0: free). An automaton `Au` gives for
every file the inner states with the forced contents; each state before a file is a partial pattern, each run of the automaton is a pattern.
The weights at `D`'s king are those of the neighbouring squares (`wD2`), so there are no states of lines.
-/

namespace Chess.R7
open Count R5 R6

/-- Factor of a cell. -/
def cellE2 (df dr f r : Nat) : Nat := match dcls df dr f r with | .n => 1 | .h => 8 | _ => 64

/-- Weight of an officer that is not marked, with the factor of its cell, times 8. -/
def ofW2 (df dr f r : Nat) (m : Fl) : Nat := cellE2 df dr f r * (wM m * wD2 (dcls df dr f r)) / 64

/-- The terms of a cell for the state `j` with the forced contents `c`, factor `e`, weights `W` by the class at `M`'s king. -/
def cell1 (F R df dr f r e : Nat) (W : Fl → Nat) (c j : Nat) : List Tm :=
  if f = F ∧ r = R then (if c = 0 then [.km j] else [])
  else if f = df ∧ r = dr then (if c = 0 then [.kd j] else [])
  else match c with
    | 0 => .em e j :: mnT F R df dr e f r W j
    | 1 => [.of (8 * e) (8 * e) j]
    | 4 => if pawnRk r then [if absd f F = 1 ∧ r = R + 1 then .wp e j else .pn e j] else []
    | _ => [.em e j]

/-- The same with the weights for two checkers. -/
def cellQ (F R df dr f r c j : Nat) : List Tm := cell1 F R df dr f r (cellE2 df dr f r) (ofW2 df dr f r) c j

/-- The part of an automaton for a file. -/
structure Au where
  /-- forced contents for each inner state -/
  cd : List (List Nat)
  inn : List (List Nat)
  out : List (Option Nat)
  mx : List (List (Nat × Nat))
  deriving DecidableEq, Repr, Inhabited

/-- File `f` with the part `A` of the automaton. -/
def fileP (F R df dr f : Nat) (A : Au) : Fr :=
  { kg := decide (f = F)
    cs := (List.range 8).map fun r => ⟨kmP F R f r, (List.range A.cd.length).map fun j => cellQ F R df dr f r ((A.cd.getD j []).getD r 0) j⟩
    inn := A.inn
    out := A.out
    mx := A.mx }

/-! ## The patterns -/

def sqK (df dr : Nat) : Sq := ⟨(8 * dr + df) % 64, by omega⟩

/-- Forced contents of the square `(f, r)` in a pattern. -/
def codeQ (K : Sq) (q : DC.Pat) (f r : Nat) : Nat :=
  let s := 8 * r + f
  if q.x.val = s then 1 else if q.y.val = s then (if q.ty = .pO then 4 else 1)
  else if (q.empty K).any fun t => t.val == s then 3 else 0

/-- The patterns with their factors, times 100. -/
def patL (DK df dr : Nat) : List (Nat × DC.Pat) :=
  ((DC.pats DK (sqK df dr)).filter fun q => decide (q.x ≠ q.y)).map fun q => (rT q.ty, q)

end Chess.R7
