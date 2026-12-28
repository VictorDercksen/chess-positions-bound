import ChessBound.R7PatGen
import ChessBound.R7NumE
import ChessBound.R7NumI
import ChessBound.R7Mop22
import ChessBound.R7Mop25
import ChessBound.R7Mop05
set_option maxRecDepth 100000
set_option Elab.async false
run_cmd Chess.R7.Gen.addPairP 4 3 3 0 3 0 12
#print axioms Chess.R7.P33_03
#check @Chess.R7.P33_03
run_cmd Chess.R7.Gen.addPairP 4 4 1 2 5 0 12
run_cmd Chess.R7.Gen.addPairP 4 0 0 3 3 0 12
#print axioms Chess.R7.P00_33
