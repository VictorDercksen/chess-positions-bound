import ChessBound.R7Gen
import ChessBound.R7BtI
/-! Values at the end of machine I for a group of squares of M's king and a type of the square of D's king (generated, checked by the kernel). -/
set_option maxRecDepth 100000
set_option Elab.async false
run_cmd Chess.R7.Gen.addTop7 2 5
