import ChessBound.R8ZFin
import ChessBound.R8XZr
import ChessBound.R8CfRowcZ
import ChessBound.R8CfRowdZ
/-! # No officer of `M` attacks `D`'s king: the result, `tableS0E : R8.TableS0 0 3`, `tableS0I : R8.TableS0 3 6` -/

namespace Chess.R5.T.Typ.Cf

theorem dZ_ok : DZ Ex.Z.WL := ⟨rowscZ, rowsdZ, Ex.Z.wt, Ex.Z.wok, Ex.Z.ck, Ex.Z.all⟩
theorem tableS0E : R8.TableS0 0 3 := z_all dZ_ok (by decide)
theorem tableS0I : R8.TableS0 3 6 := z_all dZ_ok (by decide)

end Chess.R5.T.Typ.Cf

#print axioms Chess.R5.T.Typ.Cf.tableS0E
#print axioms Chess.R5.T.Typ.Cf.tableS0I
