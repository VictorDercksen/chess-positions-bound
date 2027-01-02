import ChessBound.R7Cert
import ChessBound.R6TabE
import ChessBound.R6CrTab
/-!
# The tables and the certificates together: `Hy` without hypotheses

`R6TabE`: the tables for at most one checker and for two checkers. `R6CrTab`: castling. `R7Cert`: the certificates of the five machines.
-/

namespace Chess.R7

/-- Everything that the runs of the squares use. -/
theorem hy : Hy := Hy.ofTab R5.T.Typ.Cf.tableS1E R5.T.Typ.Cf.tableS1I R5.T.Typ.Cf.tableS2E R5.T.Typ.Cf.tableS2I R5.T.Typ.Cr.tab3E R5.T.Typ.Cr.tab3I

end Chess.R7
