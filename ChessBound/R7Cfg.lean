import ChessBound.R6IfaceE
/-!
# Constants of the machines, for the programs that write the modules

One place for the choice: constants, factors for at most one checker, factors for two checkers, types `lo ≤ td < hi` of the square of `D`'s king.
-/

namespace Chess.R7.Gen
open Chess.R6

/-- PRESENT data for the types 3 to 5, only for tests: `TableS1E` is not proved for them. -/
def c6I (n a b f : Nat) : Nat := c6 3 n a b f

structure Cfg where
  (lo hi : Nat)
  (c f m : Lean.Name)
  (fv mv : List (List (List Nat)))

/-- Tags that begin with `E`: types 0 to 2, the others types 3 to 5. -/
def cfg (X : String) : Cfg :=
  if X.startsWith "E" then { lo := 0, hi := 3, c := ``c6E, f := ``fXE, m := ``mXE, fv := fXE, mv := mXE }
  else { lo := 3, hi := 6, c := ``c6I, f := ``fT6, m := ``mT6, fv := fT6, mv := mT6 }

end Chess.R7.Gen
