import ChessBound.R9Gen
import ChessBound.R9NumT4
import ChessBound.R9NumT4f
import ChessBound.R7S43I
set_option maxRecDepth 100000
set_option Elab.async false
r9_top "T4" 2 5
r9_s1_test "T4" 4 3 3 5
run_cmd do
  let some a := (← Lean.getEnv).find? `Chess.R7.w1_43_35 | throwError "x"
  Lean.logInfo m!"{a.type}"
