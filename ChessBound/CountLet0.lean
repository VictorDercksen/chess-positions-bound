import ChessBound.CountRank7
import ChessBound.CountLVFast
import ChessBound.CountTab
/-!
Kernel check of the letter bounds for 0 to 7 men. The modules `CountRank0` to
`CountRank7` and `CountLet0` to `CountLet3` form an import chain, so that only one of them is
built at a time (about 3 GB for this file).
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem let0 : chkK matTab 0 ccT0 = true := by decide +kernel
theorem let1 : chkK matTab 1 ccT1 = true := by decide +kernel
theorem let2 : chkK matTab 2 ccT2 = true := by decide +kernel
theorem let3 : chkK matTab 3 ccT3 = true := by decide +kernel
theorem let4 : chkK matTab 4 ccT4 = true := by decide +kernel
theorem let5 : chkK matTab 5 ccT5 = true := by decide +kernel
theorem let6 : chkK matTab 6 ccT6 = true := by decide +kernel
theorem let7 : chkK matTab 7 ccT7 = true := by decide +kernel

end Chess.Count
