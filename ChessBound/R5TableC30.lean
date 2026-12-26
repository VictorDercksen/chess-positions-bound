import ChessBound.R5TableC29
/-! Check of the constants for 30 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 30
theorem x30_0 : [0,1,2,3,4,5].all (chkX PDt XL30 30) = true := by decide +kernel
theorem x30_1 : [6,7,8,9,10,11].all (chkX PDt XL30 30) = true := by decide +kernel
theorem x30_2 : [12,13,14,15,16].all (chkX PDt XL30 30) = true := by decide +kernel

theorem X30_ok : XOk XL30 30 := X_all (by decide) x30_0 x30_1 x30_2

theorem c30_0 : chkG XL30 30 [(0,0)] = true := by decide +kernel

theorem row30 : ∀ v < 225, 30 + sz v ≤ 30 → chkV XL30 30 (sz v) v = true :=
  chkG_ok (qs := [(0,0)]) (c30_0) (by decide +kernel)

end Chess.R5.T
