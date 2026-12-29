import ChessBound.R8ZFin
import ChessBound.R8CfRowcZ
import ChessBound.R8CfRowdZ
/-! # Table of the pawn run: the result, `tablePE : R8.TableP 0 3`, `tablePI : R8.TableP 3 6` -/

namespace Chess.R5.T.Typ.Cf

theorem tablePE : R8.TableP 0 3 := z_all rowscZ rowsdZ (by decide)
theorem tablePI : R8.TableP 3 6 := z_all rowscZ rowsdZ (by decide)

end Chess.R5.T.Typ.Cf

#print axioms Chess.R5.T.Typ.Cf.tablePE
#print axioms Chess.R5.T.Typ.Cf.tablePI
