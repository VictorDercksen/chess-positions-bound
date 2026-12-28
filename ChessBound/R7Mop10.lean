import ChessBound.R7Gen
import ChessBound.R7BtEs
import ChessBound.R7BtEt
/-! Values at the end for two checkers, group 1 of the squares of M's king, type 0 of D's king (generated, checked by the kernel). -/
set_option maxRecDepth 100000
set_option Elab.async false
run_cmd Chess.R7.Gen.addTopM 1 0
