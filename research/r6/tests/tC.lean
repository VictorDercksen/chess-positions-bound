import ChessBound.R7PatGen
import ChessBound.R7NumE
import ChessBound.R7Mop22
import ChessBound.R7Top22
set_option maxRecDepth 100000
set_option Elab.async false
run_cmd Chess.R7.Gen.addPairP 4 3 3 0 3 1 12
run_cmd Chess.R7.Gen.addPairT 4 3 3 0 3 1
run_cmd Chess.R7.Gen.addPairT 4 3 3 0 4 0
#print axioms Chess.R7.S33_04_v
