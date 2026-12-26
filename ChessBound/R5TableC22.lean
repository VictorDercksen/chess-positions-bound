import ChessBound.R5TableC21
/-! Check of the constants for 22 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 22
theorem x22_0 : [0,1,2,3,4,5].all (chkX PDt XL22 22) = true := by decide +kernel
theorem x22_1 : [6,7,8,9,10,11].all (chkX PDt XL22 22) = true := by decide +kernel
theorem x22_2 : [12,13,14,15,16].all (chkX PDt XL22 22) = true := by decide +kernel

theorem X22_ok : XOk XL22 22 := X_all (by decide) x22_0 x22_1 x22_2

theorem c22_0 : chkG XL22 22 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c22_1 : chkG XL22 22 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c22_2 : chkG XL22 22 [(5,0),(5,1)] = true := by decide +kernel
theorem c22_3 : chkG XL22 22 [(5,2),(5,3)] = true := by decide +kernel
theorem c22_4 : chkG XL22 22 [(6,0),(6,1)] = true := by decide +kernel
theorem c22_5 : chkG XL22 22 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c22_6 : chkG XL22 22 [(7,0),(7,1)] = true := by decide +kernel
theorem c22_7 : chkG XL22 22 [(7,2),(7,3)] = true := by decide +kernel
theorem c22_8 : chkG XL22 22 [(7,4),(8,0)] = true := by decide +kernel
theorem c22_9 : chkG XL22 22 [(8,1),(8,2)] = true := by decide +kernel
theorem c22_10 : chkG XL22 22 [(8,3),(8,4)] = true := by decide +kernel

theorem row22 : ∀ v < 225, 22 + sz v ≤ 30 → chkV XL22 22 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)]))))))))))) (chkG_app c22_0 (chkG_app c22_1 (chkG_app c22_2 (chkG_app c22_3 (chkG_app c22_4 (chkG_app c22_5 (chkG_app c22_6 (chkG_app c22_7 (chkG_app c22_8 (chkG_app c22_9 (c22_10))))))))))) (by decide +kernel)

end Chess.R5.T
