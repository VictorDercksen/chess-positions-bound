import ChessBound.R5TableC14
/-! Check of the constants for 15 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 15
theorem x15_0 : [0,1,2,3,4,5].all (chkX PDt XL15 15) = true := by decide +kernel
theorem x15_1 : [6,7,8,9,10,11].all (chkX PDt XL15 15) = true := by decide +kernel
theorem x15_2 : [12,13,14,15,16].all (chkX PDt XL15 15) = true := by decide +kernel

theorem X15_ok : XOk XL15 15 := X_all (by decide) x15_0 x15_1 x15_2

theorem c15_0 : chkG XL15 15 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c15_1 : chkG XL15 15 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c15_2 : chkG XL15 15 [(5,0),(5,1)] = true := by decide +kernel
theorem c15_3 : chkG XL15 15 [(5,2),(5,3)] = true := by decide +kernel
theorem c15_4 : chkG XL15 15 [(6,0),(6,1)] = true := by decide +kernel
theorem c15_5 : chkG XL15 15 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c15_6 : chkG XL15 15 [(7,0),(7,1)] = true := by decide +kernel
theorem c15_7 : chkG XL15 15 [(7,2),(7,3)] = true := by decide +kernel
theorem c15_8 : chkG XL15 15 [(7,4),(8,0)] = true := by decide +kernel
theorem c15_9 : chkG XL15 15 [(8,1),(8,2)] = true := by decide +kernel
theorem c15_10 : chkG XL15 15 [(8,3),(8,4)] = true := by decide +kernel
theorem c15_11 : chkG XL15 15 [(9,0),(9,1)] = true := by decide +kernel
theorem c15_12 : chkG XL15 15 [(9,2),(9,3)] = true := by decide +kernel
theorem c15_13 : chkG XL15 15 [(9,4),(10,0)] = true := by decide +kernel
theorem c15_14 : chkG XL15 15 [(10,1),(10,2)] = true := by decide +kernel
theorem c15_15 : chkG XL15 15 [(10,3),(10,4)] = true := by decide +kernel
theorem c15_16 : chkG XL15 15 [(11,0)] = true := by decide +kernel
theorem c15_17 : chkG XL15 15 [(11,1)] = true := by decide +kernel
theorem c15_18 : chkG XL15 15 [(11,2),(11,3)] = true := by decide +kernel
theorem c15_19 : chkG XL15 15 [(12,0)] = true := by decide +kernel
theorem c15_20 : chkG XL15 15 [(12,1)] = true := by decide +kernel
theorem c15_21 : chkG XL15 15 [(12,2)] = true := by decide +kernel
theorem c15_22 : chkG XL15 15 [(13,0)] = true := by decide +kernel
theorem c15_23 : chkG XL15 15 [(13,1)] = true := by decide +kernel
theorem c15_24 : chkG XL15 15 [(14,0),(14,1),(15,0)] = true := by decide +kernel

theorem row15 : ∀ v < 225, 15 + sz v ≤ 30 → chkV XL15 15 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)]))))))))))))))))))))))))) (chkG_app c15_0 (chkG_app c15_1 (chkG_app c15_2 (chkG_app c15_3 (chkG_app c15_4 (chkG_app c15_5 (chkG_app c15_6 (chkG_app c15_7 (chkG_app c15_8 (chkG_app c15_9 (chkG_app c15_10 (chkG_app c15_11 (chkG_app c15_12 (chkG_app c15_13 (chkG_app c15_14 (chkG_app c15_15 (chkG_app c15_16 (chkG_app c15_17 (chkG_app c15_18 (chkG_app c15_19 (chkG_app c15_20 (chkG_app c15_21 (chkG_app c15_22 (chkG_app c15_23 (c15_24))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
