import ChessBound.R7Asm
import ChessBound.R7Cfg
import ChessBound.R7BtE
import ChessBound.R7BtI
import ChessBound.R7BtEs
import ChessBound.R7BtIs
import ChessBound.R7BtEt
import ChessBound.R7BtIt
/-!
# What the runs use: the tables and the certificates of the six machines
-/

namespace Chess.R7
open Chess.R6 Chess.R7.Gen

structure Hy : Prop where
  t1E : Tab1 0 3 fX fXB c7E
  t1I : Tab1 3 6 fX fXB c7I
  t2E : Tab2 0 3 mX mXB c7E
  t2I : Tab2 3 6 mX mXB c7I
  t3E : Tab3 0 3 rkE7 c7E
  t3I : Tab3 3 6 rkI7 c7I
  mE : Chess.C7.E.OK
  mI : Chess.C7.I.OK
  mEs : Chess.C7.Es.OK
  mIs : Chess.C7.Is.OK
  mEt : Chess.C7.Et.OK
  mIt : Chess.C7.It.OK

/-- What is still open: the tables of the interface, the table for castling, the certificates. -/
theorem Hy.of (h1 : TableS1E) (h2 : TableS1I) (h3 : TableS2E) (h4 : TableS2I) (h5 : Tab3 0 3 rkE7 c7E) (h6 : Tab3 3 6 rkI7 c7I)
    (m1 : Chess.C7.E.OK) (m2 : Chess.C7.I.OK) (m3 : Chess.C7.Es.OK) (m4 : Chess.C7.Is.OK) (m5 : Chess.C7.Et.OK) (m6 : Chess.C7.It.OK) : Hy :=
  ⟨tab1E h1, tab1I h2, tab2E h3, tab2I h4, h5, h6, m1, m2, m3, m4, m5, m6⟩

end Chess.R7
