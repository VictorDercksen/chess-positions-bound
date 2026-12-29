import ChessBound.R7Cfg
import ChessBound.R8TabC
/-!
# Constants of the machines for two checkers with an own table (`F2`: types 0 to 2 of `D`'s king, `J2`: types 3 to 5), for the programs
-/

namespace Chess.R7.V.Gen
open Chess.R7 Chess.R7.Gen

def cfg8 (X : String) : Cfg :=
  if X == "F2" then { lo := 0, hi := 3, c := ``Chess.R8.d2E, r := ``rkE7, rv := rkE7 }
  else if X == "J2" then { lo := 3, hi := 6, c := ``Chess.R8.d2I, r := ``rkI7, rv := rkI7 }
  else cfg X

end Chess.R7.V.Gen
