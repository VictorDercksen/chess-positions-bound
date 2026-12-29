import ChessBound.R9Gen
import ChessBound.R7NumIt
import ChessBound.R9NumItz
import ChessBound.R9Total
set_option maxRecDepth 100000
set_option Elab.async false
r9_ptop 2 5
r9_p1_test 4 3 3 5
run_cmd do
  for n in [`Chess.R7.p1_43_35_2, `Chess.R7.p1_43_35_4] do
    let some a := (← Lean.getEnv).find? n | throwError "x"
    Lean.logInfo m!"{a.type}"
#print axioms Chess.R7.W.reachable_cardW
