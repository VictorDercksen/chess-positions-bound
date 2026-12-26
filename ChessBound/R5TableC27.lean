import ChessBound.R5TableC26
/-! Check of the constants for 27 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 27
theorem x27_0 : [0,1,2,3,4,5].all (chkX PDt XL27 27) = true := by decide +kernel
theorem x27_1 : [6,7,8,9,10,11].all (chkX PDt XL27 27) = true := by decide +kernel
theorem x27_2 : [12,13,14,15,16].all (chkX PDt XL27 27) = true := by decide +kernel

theorem X27_ok : XOk XL27 27 := X_all (by decide) x27_0 x27_1 x27_2

theorem c27_0 : chkG XL27 27 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel

theorem row27 : ∀ v < 225, 27 + sz v ≤ 30 → chkV XL27 27 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)]) (c27_0) (by decide +kernel)

end Chess.R5.T
