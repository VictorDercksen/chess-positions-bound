import ChessBound.R9Gen
import ChessBound.R9NumT3
import ChessBound.R9NumT3f
import ChessBound.R7S43I
set_option maxRecDepth 100000
set_option Elab.async false
r9_top "T3" 2 5
r9_s1_test "T3" 4 3 3 5
run_cmd do
  let some a := (← Lean.getEnv).find? `Chess.R7.w1_43_35 | return
  Lean.logInfo m!"{a.type}"
