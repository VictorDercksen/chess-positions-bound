import ChessBound.CountRank5
/-!
Kernel evaluation of the geometry sums for a king on rank 7. The modules `CountRank0` to
`CountRank7` import each other in a chain, so that they are built one after the other: each needs
about 5 GB of memory.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem rank6_black : rankOK .black 6 (ccOf ccT .black)
    89153037626779467050895316611967961770542206164349676800 = true := by
  decide +kernel

theorem rank6_white : rankOK .white 6 (ccOf ccT .white)
    96555724916053482149743411477361104813164257968956776704 = true := by
  decide +kernel

end Chess.Count
