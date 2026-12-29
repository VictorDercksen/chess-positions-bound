import ChessBound.R8Hy
import ChessBound.R9Hyp
import ChessBound.R8ZTab
import ChessBound.R9CE3All
import ChessBound.R9CI3All
/-!
# Stage C: the hypotheses of `countC` without hypotheses

`R8Hy`: stage B. `R8ZTab`: the table of the pawn run. `R9CE3All`, `R9CI3All`: machines with marks of both colors.
-/

namespace Chess.R7

theorem hyC : W.HyC := W.HyC.of hy8 R5.T.Typ.Cf.tablePE R5.T.Typ.Cf.tablePI Chess.C7.E3.mach Chess.C7.I3.mach

end Chess.R7
