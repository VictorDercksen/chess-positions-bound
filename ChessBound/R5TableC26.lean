import ChessBound.R5TableC25
/-! Check of the constants for 26 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 26
theorem x26_0 : [0,1,2,3,4,5].all (chkX PDt XL26 26) = true := by decide +kernel
theorem x26_1 : [6,7,8,9,10,11].all (chkX PDt XL26 26) = true := by decide +kernel
theorem x26_2 : [12,13,14,15,16].all (chkX PDt XL26 26) = true := by decide +kernel

theorem X26_ok : XOk XL26 26 := X_all (by decide) x26_0 x26_1 x26_2

theorem c26_0 : chkG XL26 26 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c26_1 : chkG XL26 26 [(4,0),(4,1),(4,2)] = true := by decide +kernel

theorem row26 : ∀ v < 225, 26 + sz v ≤ 30 → chkV XL26 26 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)])) (chkG_app c26_0 (c26_1)) (by decide +kernel)

end Chess.R5.T
