import ChessBound.R7Hyp
import ChessBound.R7CEAll
import ChessBound.R7CIAll
import ChessBound.R7CEsAll
import ChessBound.R7CEtAll
import ChessBound.R7CItAll
/-!
# The certificates of the five machines are proved: `Hy` follows from the tables
-/

namespace Chess.R7
open Chess.R6

theorem Hy.ofTab (h1 : TableS1E) (h2 : TableS1I) (h3 : TableS2E) (h4 : TableS2I) (h5 : Tab3W 0 3 rkEW c7E) (h6 : Tab3W 3 6 rkIW c7I) : Hy :=
  Hy.of h1 h2 h3 h4 h5 h6 Chess.C7.E.mach Chess.C7.I.mach Chess.C7.Es.mach Chess.C7.Et.mach Chess.C7.It.mach

end Chess.R7
