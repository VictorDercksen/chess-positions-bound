import ChessBound.CountRank2
/-!
Kernel evaluation of the geometry sums for a king on rank 4. The modules `CountRank0` to
`CountRank7` import each other in a chain, so that they are built one after the other: each needs
about 5 GB of memory.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem rank3_black : rankOK .black 3 (ccOf ccT .black)
    70128650774575476366902772416031892302027317543243596430 = true := by
  decide +kernel

theorem rank3_white : rankOK .white 3 (ccOf ccT .white)
    70431215087807528518292441893135107903249489238394141294 = true := by
  decide +kernel

end Chess.Count
