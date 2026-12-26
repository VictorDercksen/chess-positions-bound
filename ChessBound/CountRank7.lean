import ChessBound.CountRank6
/-!
Kernel evaluation of the geometry sums for a king on rank 8. The modules `CountRank0` to
`CountRank7` import each other in a chain, so that they are built one after the other: each needs
about 5 GB of memory.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem rank7_black : rankOK .black 7 (ccOf ccT .black)
    134044340034566728968053858095683636607688062966050062336 = true := by
  decide +kernel

theorem rank7_white : rankOK .white 7 (ccOf ccT .white)
    144307124368424037964262230477709427566947807901339615232 = true := by
  decide +kernel

end Chess.Count
