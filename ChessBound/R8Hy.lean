import ChessBound.R7Hy
import ChessBound.R8Asm
import ChessBound.R8CF2All
import ChessBound.R8CJ2All
import ChessBound.R8Tab
import ChessBound.E7Asm
import ChessBound.E7CPAll
import ChessBound.E7CPtAll
/-!
# Stage B: the hypotheses of `count8` without hypotheses

`R7Hy`: tables for at most one checker and castling, machines. `R8Tab`: the own table for two checkers. `E7`: en passant.
-/

namespace Chess.R7

theorem hy8 : V.Hy8 := V.Hy8.of hy R5.T.Typ.Cg.tableS2ME R5.T.Typ.Cg.tableS2MI Chess.C7.F2.mach Chess.C7.J2.mach
theorem hyE : Ep.HyE := Ep.HyE.of hy Chess.C7.P.mach Chess.C7.Pt.mach

end Chess.R7
