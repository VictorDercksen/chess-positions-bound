import ChessBound.R5TableC23
/-! Check of the constants for 24 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 24
theorem x24_0 : [0,1,2,3,4,5].all (chkX PDt XL24 24) = true := by decide +kernel
theorem x24_1 : [6,7,8,9,10,11].all (chkX PDt XL24 24) = true := by decide +kernel
theorem x24_2 : [12,13,14,15,16].all (chkX PDt XL24 24) = true := by decide +kernel

theorem X24_ok : XOk XL24 24 := X_all (by decide) x24_0 x24_1 x24_2

theorem c24_0 : chkG XL24 24 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c24_1 : chkG XL24 24 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c24_2 : chkG XL24 24 [(5,0),(5,1)] = true := by decide +kernel
theorem c24_3 : chkG XL24 24 [(5,2),(5,3)] = true := by decide +kernel
theorem c24_4 : chkG XL24 24 [(6,0),(6,1)] = true := by decide +kernel
theorem c24_5 : chkG XL24 24 [(6,2),(6,3),(6,4)] = true := by decide +kernel

theorem row24 : ∀ v < 225, 24 + sz v ≤ 30 → chkV XL24 24 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)])))))) (chkG_app c24_0 (chkG_app c24_1 (chkG_app c24_2 (chkG_app c24_3 (chkG_app c24_4 (c24_5)))))) (by decide +kernel)

end Chess.R5.T
