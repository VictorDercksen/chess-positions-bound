import ChessBound.CountLet0
/-!
Kernel check of the letter bounds for 8 to 15 men. The modules `CountRank0` to
`CountRank7` and `CountLet0` to `CountLet3` form an import chain, so that only one of them is
built at a time (about 3 GB for this file).
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem let8 : chkK matTab 8 ccT8 = true := by decide +kernel
theorem let9 : chkK matTab 9 ccT9 = true := by decide +kernel
theorem let10 : chkK matTab 10 ccT10 = true := by decide +kernel
theorem let11 : chkK matTab 11 ccT11 = true := by decide +kernel
theorem let12 : chkK matTab 12 ccT12 = true := by decide +kernel
theorem let13 : chkK matTab 13 ccT13 = true := by decide +kernel
theorem let14 : chkK matTab 14 ccT14 = true := by decide +kernel
theorem let15 : chkK matTab 15 ccT15 = true := by decide +kernel

end Chess.Count
