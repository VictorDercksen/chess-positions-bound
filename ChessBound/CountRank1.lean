import ChessBound.CountRank0
/-!
Kernel evaluation of the geometry sums for a king on rank 2. The modules `CountRank0` to
`CountRank7` import each other in a chain, so that they are built one after the other: each needs
about 5 GB of memory.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem rank1_black : rankOK .black 1 (ccOf ccT .black)
    96555724916053482149743411477361104813164257968956776704 = true := by
  decide +kernel

theorem rank1_white : rankOK .white 1 (ccOf ccT .white)
    89153037626779467050895316611967961770542206164349676800 = true := by
  decide +kernel

end Chess.Count
