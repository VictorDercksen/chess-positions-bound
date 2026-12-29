import ChessBound.R9Asm
import ChessBound.R9PIface
import ChessBound.R9BtE3
import ChessBound.R9BtI3
/-!
# What stage C uses

`Hy8` (tables and machines of stage B), the table of the pawn run, the certificates of the machines with marks of both colors.
-/

namespace Chess.R7.W
open Count R5 R6

structure HyC : Prop where
  h8 : Chess.R7.V.Hy8
  tPE : Tab1P 0 3 hBX c7E
  tPI : Tab1P 3 6 hBX c7I
  mE3 : Chess.C7.E3.OK
  mI3 : Chess.C7.I3.OK

theorem HyC.of (h : Chess.R7.V.Hy8) (h1 : TableP 0 3) (h2 : TableP 3 6) (m1 : Chess.C7.E3.OK) (m2 : Chess.C7.I3.OK) : HyC := ⟨h, tabPE h1, tabPI h2, m1, m2⟩

end Chess.R7.W
