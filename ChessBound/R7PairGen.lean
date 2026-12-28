import ChessBound.R7Gen
/-! # Programs that write the evaluation of pairs of kings, at most one checker -/

namespace Chess.R7.Gen
open Lean Elab Command Meta Chess Chess.Count Chess.R5 Chess.R6 Chess.R7 Chess.R5.Gen Chess.R6.Gen

def frT : Expr := c0 ``Fr

def hcE (X : String) (topE flE : Expr) (k : Nat) : Expr := mkApp4 (c0 ``HC7) (e7 s!"{X}_BM") topE flE (lit k)

def dsN7 (x : Nat) : Nat := (List.range 8).foldl (fun s i => s + (x >>> (200 * i)) % 2 ^ 200) 0

end Chess.R7.Gen
