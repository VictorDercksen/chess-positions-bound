import ChessBound.R7Gen
import ChessBound.R7BtT3
set_option maxRecDepth 100000
set_option Elab.async false
run_cmd do for k in List.range 8 do Chess.R7.Gen.addTab7 "T3f" (7 - k)
