import ChessBound.R5TableC15
/-! Check of the constants for 16 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 16
theorem x16_0 : [0,1,2,3,4,5].all (chkX PDt XL16 16) = true := by decide +kernel
theorem x16_1 : [6,7,8,9,10,11].all (chkX PDt XL16 16) = true := by decide +kernel
theorem x16_2 : [12,13,14,15,16].all (chkX PDt XL16 16) = true := by decide +kernel

theorem X16_ok : XOk XL16 16 := X_all (by decide) x16_0 x16_1 x16_2

theorem c16_0 : chkG XL16 16 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c16_1 : chkG XL16 16 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c16_2 : chkG XL16 16 [(5,0),(5,1)] = true := by decide +kernel
theorem c16_3 : chkG XL16 16 [(5,2),(5,3)] = true := by decide +kernel
theorem c16_4 : chkG XL16 16 [(6,0),(6,1)] = true := by decide +kernel
theorem c16_5 : chkG XL16 16 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c16_6 : chkG XL16 16 [(7,0),(7,1)] = true := by decide +kernel
theorem c16_7 : chkG XL16 16 [(7,2),(7,3)] = true := by decide +kernel
theorem c16_8 : chkG XL16 16 [(7,4),(8,0)] = true := by decide +kernel
theorem c16_9 : chkG XL16 16 [(8,1),(8,2)] = true := by decide +kernel
theorem c16_10 : chkG XL16 16 [(8,3),(8,4)] = true := by decide +kernel
theorem c16_11 : chkG XL16 16 [(9,0),(9,1)] = true := by decide +kernel
theorem c16_12 : chkG XL16 16 [(9,2),(9,3)] = true := by decide +kernel
theorem c16_13 : chkG XL16 16 [(9,4),(10,0)] = true := by decide +kernel
theorem c16_14 : chkG XL16 16 [(10,1),(10,2)] = true := by decide +kernel
theorem c16_15 : chkG XL16 16 [(10,3),(10,4)] = true := by decide +kernel
theorem c16_16 : chkG XL16 16 [(11,0)] = true := by decide +kernel
theorem c16_17 : chkG XL16 16 [(11,1)] = true := by decide +kernel
theorem c16_18 : chkG XL16 16 [(11,2),(11,3)] = true := by decide +kernel
theorem c16_19 : chkG XL16 16 [(12,0)] = true := by decide +kernel
theorem c16_20 : chkG XL16 16 [(12,1)] = true := by decide +kernel
theorem c16_21 : chkG XL16 16 [(12,2)] = true := by decide +kernel
theorem c16_22 : chkG XL16 16 [(13,0)] = true := by decide +kernel
theorem c16_23 : chkG XL16 16 [(13,1)] = true := by decide +kernel
theorem c16_24 : chkG XL16 16 [(14,0),(14,1)] = true := by decide +kernel

theorem row16 : ∀ v < 225, 16 + sz v ≤ 30 → chkV XL16 16 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1)]))))))))))))))))))))))))) (chkG_app c16_0 (chkG_app c16_1 (chkG_app c16_2 (chkG_app c16_3 (chkG_app c16_4 (chkG_app c16_5 (chkG_app c16_6 (chkG_app c16_7 (chkG_app c16_8 (chkG_app c16_9 (chkG_app c16_10 (chkG_app c16_11 (chkG_app c16_12 (chkG_app c16_13 (chkG_app c16_14 (chkG_app c16_15 (chkG_app c16_16 (chkG_app c16_17 (chkG_app c16_18 (chkG_app c16_19 (chkG_app c16_20 (chkG_app c16_21 (chkG_app c16_22 (chkG_app c16_23 (c16_24))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
