import ChessBound.R5TableC28
/-! Check of the constants for 29 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 29
theorem x29_0 : [0,1,2,3,4,5].all (chkX PDt XL29 29) = true := by decide +kernel
theorem x29_1 : [6,7,8,9,10,11].all (chkX PDt XL29 29) = true := by decide +kernel
theorem x29_2 : [12,13,14,15,16].all (chkX PDt XL29 29) = true := by decide +kernel

theorem X29_ok : XOk XL29 29 := X_all (by decide) x29_0 x29_1 x29_2

theorem c29_0 : chkG XL29 29 [(0,0),(1,0)] = true := by decide +kernel

theorem row29 : ∀ v < 225, 29 + sz v ≤ 30 → chkV XL29 29 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0)]) (c29_0) (by decide +kernel)

end Chess.R5.T
