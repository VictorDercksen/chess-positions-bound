import ChessBound.R7Asm
import ChessBound.R7Cfg
import ChessBound.R7BtE
import ChessBound.R7BtI
import ChessBound.R7BtEs
import ChessBound.R7BtIs
/-!
# What the runs use: the tables and the certificates of the four machines
-/

namespace Chess.R7
open Chess.R6 Chess.R7.Gen

structure Hy : Prop where
  t1E : Tab1 0 3 fXE c6E
  t1I : Tab1 3 6 fT6 c6I
  t2E : Tab2 0 3 mXE c6E
  t2I : Tab2 3 6 mT6 c6I
  t3E : Tab3 0 3 rkE7 c6E
  t3I : Tab3 3 6 rkI7 c6I
  mE : Chess.C7.E.OK
  mI : Chess.C7.I.OK
  mEs : Chess.C7.Es.OK
  mIs : Chess.C7.Is.OK

end Chess.R7
