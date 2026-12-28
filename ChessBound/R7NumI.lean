import ChessBound.R7Gen
/-! Machine I: tables and steps written out (generated, checked by the kernel). -/
set_option maxRecDepth 100000
set_option Elab.async false
run_cmd Chess.R7.Gen.addMach "I"
run_cmd do for k in List.range 8 do Chess.R7.Gen.addTab7 "I" (7 - k)
