import ChessBound.CountLet1
/-!
Kernel check of the letter bounds for 16 to 23 men. The modules `CountRank0` to
`CountRank7` and `CountLet0` to `CountLet3` form an import chain, so that only one of them is
built at a time (about 3 GB for this file).
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem let16 : chkK matTab 16 ccT16 = true := by decide +kernel
theorem let17 : chkK matTab 17 ccT17 = true := by decide +kernel
theorem let18 : chkK matTab 18 ccT18 = true := by decide +kernel
theorem let19 : chkK matTab 19 ccT19 = true := by decide +kernel
theorem let20 : chkK matTab 20 ccT20 = true := by decide +kernel
theorem let21 : chkK matTab 21 ccT21 = true := by decide +kernel
theorem let22 : chkK matTab 22 ccT22 = true := by decide +kernel
theorem let23 : chkK matTab 23 ccT23 = true := by decide +kernel

end Chess.Count
