import ChessBound.R5TableC27
/-! Check of the constants for 28 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 28
theorem x28_0 : [0,1,2,3,4,5].all (chkX PDt XL28 28) = true := by decide +kernel
theorem x28_1 : [6,7,8,9,10,11].all (chkX PDt XL28 28) = true := by decide +kernel
theorem x28_2 : [12,13,14,15,16].all (chkX PDt XL28 28) = true := by decide +kernel

theorem X28_ok : XOk XL28 28 := X_all (by decide) x28_0 x28_1 x28_2

theorem c28_0 : chkG XL28 28 [(0,0),(1,0),(2,0),(2,1)] = true := by decide +kernel

theorem row28 : ∀ v < 225, 28 + sz v ≤ 30 → chkV XL28 28 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1)]) (c28_0) (by decide +kernel)

end Chess.R5.T
