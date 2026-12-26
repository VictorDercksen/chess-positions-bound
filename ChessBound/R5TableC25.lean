import ChessBound.R5TableC24
/-! Check of the constants for 25 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 25
theorem x25_0 : [0,1,2,3,4,5].all (chkX PDt XL25 25) = true := by decide +kernel
theorem x25_1 : [6,7,8,9,10,11].all (chkX PDt XL25 25) = true := by decide +kernel
theorem x25_2 : [12,13,14,15,16].all (chkX PDt XL25 25) = true := by decide +kernel

theorem X25_ok : XOk XL25 25 := X_all (by decide) x25_0 x25_1 x25_2

theorem c25_0 : chkG XL25 25 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c25_1 : chkG XL25 25 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c25_2 : chkG XL25 25 [(5,0),(5,1)] = true := by decide +kernel
theorem c25_3 : chkG XL25 25 [(5,2),(5,3)] = true := by decide +kernel

theorem row25 : ∀ v < 225, 25 + sz v ≤ 30 → chkV XL25 25 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)])))) (chkG_app c25_0 (chkG_app c25_1 (chkG_app c25_2 (c25_3)))) (by decide +kernel)

end Chess.R5.T
