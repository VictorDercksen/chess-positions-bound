import ChessBound.R7Gen
import ChessBound.E7BtPt
/-! Machine Pt: steps written out (generated, checked by the kernel). -/
set_option maxRecDepth 100000
set_option Elab.async false
run_cmd do for k in List.range 8 do Chess.R7.Gen.addTab7 "Pt" (7 - k)
