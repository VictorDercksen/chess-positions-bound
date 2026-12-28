import ChessBound.R7RunGen
import ChessBound.R7NumE
import ChessBound.R7Top22
import ChessBound.R7NumEt
import ChessBound.R7Sop22
set_option maxRecDepth 100000
set_option Elab.async false
run_cmd Chess.R7.Gen.addSqS 4 3 3 [2] [3, 4]
#print axioms Chess.R7.s1_33_04
