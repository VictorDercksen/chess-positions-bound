import ChessBound.R7CardR
import ChessBound.R6CrEnd
open Chess Chess.R7
example {lo hi L c} (h : Chess.R5.T.Typ.Cr.Tab3W lo hi L c) : Chess.R7.Tab3W lo hi L c := h
example : Chess.R5.T.Typ.Cr.rkE = rkEW ∧ Chess.R5.T.Typ.Cr.rkI = rkIW := ⟨rfl, rfl⟩
example : Chess.R6.c6N 0 = c7E ∧ Chess.R6.c6N 3 = c7I := ⟨rfl, rfl⟩
