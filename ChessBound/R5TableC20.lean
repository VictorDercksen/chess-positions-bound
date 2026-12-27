import ChessBound.R5TableC19
/-! Check of the constants for 20 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 20
theorem x20_0 : [0,1,2,3,4,5].all (chkX PDt XL20 20) = true := by decide +kernel
theorem x20_1 : [6,7,8,9,10,11].all (chkX PDt XL20 20) = true := by decide +kernel
theorem x20_2 : [12,13,14,15,16].all (chkX PDt XL20 20) = true := by decide +kernel

theorem X20_ok : XOk XL20 20 := X_all (by decide) x20_0 x20_1 x20_2

theorem c20_0 : chkG XL20 20 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c20_1 : chkG XL20 20 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c20_2 : chkG XL20 20 [(5,0),(5,1)] = true := by decide +kernel
theorem c20_3 : chkG XL20 20 [(5,2),(5,3)] = true := by decide +kernel
theorem c20_4 : chkG XL20 20 [(6,0),(6,1)] = true := by decide +kernel
theorem c20_5 : chkG XL20 20 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c20_6 : chkG XL20 20 [(7,0),(7,1)] = true := by decide +kernel
theorem c20_7 : chkG XL20 20 [(7,2),(7,3)] = true := by decide +kernel
theorem c20_8 : chkG XL20 20 [(7,4),(8,0)] = true := by decide +kernel
theorem c20_9 : chkG XL20 20 [(8,1),(8,2)] = true := by decide +kernel
theorem c20_10 : chkG XL20 20 [(8,3),(8,4)] = true := by decide +kernel
theorem c20_11 : chkG XL20 20 [(9,0),(9,1)] = true := by decide +kernel
theorem c20_12 : chkG XL20 20 [(9,2),(9,3)] = true := by decide +kernel
theorem c20_13 : chkG XL20 20 [(9,4),(10,0)] = true := by decide +kernel
theorem c20_14 : chkG XL20 20 [(10,1),(10,2)] = true := by decide +kernel
theorem c20_15 : chkG XL20 20 [(10,3),(10,4)] = true := by decide +kernel

theorem row20 : ∀ v < 225, 20 + sz v ≤ 30 → chkV XL20 20 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)])))))))))))))))) (chkG_app c20_0 (chkG_app c20_1 (chkG_app c20_2 (chkG_app c20_3 (chkG_app c20_4 (chkG_app c20_5 (chkG_app c20_6 (chkG_app c20_7 (chkG_app c20_8 (chkG_app c20_9 (chkG_app c20_10 (chkG_app c20_11 (chkG_app c20_12 (chkG_app c20_13 (chkG_app c20_14 (c20_15)))))))))))))))) (by decide +kernel)

end Chess.R5.T
