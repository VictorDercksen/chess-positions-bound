import ChessBound.CountRank1
/-!
Kernel evaluation of the geometry sums for a king on rank 3. The modules `CountRank0` to
`CountRank7` import each other in a chain, so that they are built one after the other: each needs
about 5 GB of memory.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem rank2_black : rankOK .black 2 (ccOf ccT .black)
    72884947307556638422479529466274147334183394676930922658 = true := by
  decide +kernel

theorem rank2_white : rankOK .white 2 (ccOf ccT .white)
    73813394590238082511259327960613645789535265808220070306 = true := by
  decide +kernel

end Chess.Count
