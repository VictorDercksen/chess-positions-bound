import ChessBound.CountRank4
/-!
Kernel evaluation of the geometry sums for a king on rank 6. The modules `CountRank0` to
`CountRank7` import each other in a chain, so that they are built one after the other: each needs
about 5 GB of memory.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem rank5_black : rankOK .black 5 (ccOf ccT .black)
    73813394590238082511259327960613645789535265808220070306 = true := by
  decide +kernel

theorem rank5_white : rankOK .white 5 (ccOf ccT .white)
    72884947307556638422479529466274147334183394676930922658 = true := by
  decide +kernel

end Chess.Count
