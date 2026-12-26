import ChessBound.CountLet2
/-!
Kernel check of the letter bounds for 24 to 30 men. The modules `CountRank0` to
`CountRank7` and `CountLet0` to `CountLet3` form an import chain, so that only one of them is
built at a time (about 3 GB for this file).
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem let24 : chkK matTab 24 ccT24 = true := by decide +kernel
theorem let25 : chkK matTab 25 ccT25 = true := by decide +kernel
theorem let26 : chkK matTab 26 ccT26 = true := by decide +kernel
theorem let27 : chkK matTab 27 ccT27 = true := by decide +kernel
theorem let28 : chkK matTab 28 ccT28 = true := by decide +kernel
theorem let29 : chkK matTab 29 ccT29 = true := by decide +kernel
theorem let30 : chkK matTab 30 ccT30 = true := by decide +kernel

end Chess.Count
