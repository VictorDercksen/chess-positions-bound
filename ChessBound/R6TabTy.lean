import ChessBound.R6TabTwo
/-!
# Table for typed squares, part 6: the marked men of the types of patterns

Kinds of the marked men with the factor of the type, times 100 (`tyA`, table `cmA` in units of `1 / 4000`), or 1 (`tyB`, `tyQ`: one type).
-/

namespace Chess.R5.T.Typ

abbrev kRQ : List Kind := [.rook, .queen]
abbrev kBQ : List Kind := [.bishop, .queen]

abbrev tyA : List (List (List Kind) × Nat) := [([kRQ, [.knight]], 100), ([kBQ, [.knight]], 103), ([kBQ, [.rook]], 101), ([kRQ, kRQ], 182),
  ([kRQ, kBQ], 182), ([kBQ, kRQ], 186), ([kBQ, kBQ], 186)]
abbrev tyB : List (List (List Kind) × Nat) := [([kRQ, [.bishop]], 1)]
abbrev tyQ : List (List (List Kind) × Nat) := [([kRQ], 1)]

end Chess.R5.T.Typ
