import ChessBound.R8ZChk
import ChessBound.R8ZIface
import ChessBound.R8CfEnd
/-! # Set `Z`, colour-free part: certificates -/

namespace Chess.R5.T.Typ.Cg
open Count Typ
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000

abbrev cZ : Ct := ⟨cmZ, 0, 1, 1, 64, wo2, wh2, R8.hX⟩
abbrev dZ : Ct := ⟨cmZ, 0, 1, 1, 64, wo2, wh2, R8.hXB⟩

end Chess.R5.T.Typ.Cg
