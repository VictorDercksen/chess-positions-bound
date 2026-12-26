import ChessBound.R5TableC7
/-! Check of the constants for 8 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 8
theorem x8_0 : [0,1,2,3,4,5].all (chkX PDt XL8 8) = true := by decide +kernel
theorem x8_1 : [6,7,8,9,10,11].all (chkX PDt XL8 8) = true := by decide +kernel
theorem x8_2 : [12,13,14,15,16].all (chkX PDt XL8 8) = true := by decide +kernel

theorem X8_ok : XOk XL8 8 := X_all (by decide) x8_0 x8_1 x8_2

theorem c8_0 : chkG XL8 8 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c8_1 : chkG XL8 8 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c8_2 : chkG XL8 8 [(5,0),(5,1)] = true := by decide +kernel
theorem c8_3 : chkG XL8 8 [(5,2),(5,3)] = true := by decide +kernel
theorem c8_4 : chkG XL8 8 [(6,0),(6,1)] = true := by decide +kernel
theorem c8_5 : chkG XL8 8 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c8_6 : chkG XL8 8 [(7,0),(7,1)] = true := by decide +kernel
theorem c8_7 : chkG XL8 8 [(7,2),(7,3)] = true := by decide +kernel
theorem c8_8 : chkG XL8 8 [(7,4),(8,0)] = true := by decide +kernel
theorem c8_9 : chkG XL8 8 [(8,1),(8,2)] = true := by decide +kernel
theorem c8_10 : chkG XL8 8 [(8,3),(8,4)] = true := by decide +kernel
theorem c8_11 : chkG XL8 8 [(9,0),(9,1)] = true := by decide +kernel
theorem c8_12 : chkG XL8 8 [(9,2),(9,3)] = true := by decide +kernel
theorem c8_13 : chkG XL8 8 [(9,4),(10,0)] = true := by decide +kernel
theorem c8_14 : chkG XL8 8 [(10,1),(10,2)] = true := by decide +kernel
theorem c8_15 : chkG XL8 8 [(10,3),(10,4)] = true := by decide +kernel
theorem c8_16 : chkG XL8 8 [(11,0)] = true := by decide +kernel
theorem c8_17 : chkG XL8 8 [(11,1)] = true := by decide +kernel
theorem c8_18 : chkG XL8 8 [(11,2),(11,3)] = true := by decide +kernel
theorem c8_19 : chkG XL8 8 [(12,0)] = true := by decide +kernel
theorem c8_20 : chkG XL8 8 [(12,1)] = true := by decide +kernel
theorem c8_21 : chkG XL8 8 [(12,2)] = true := by decide +kernel
theorem c8_22 : chkG XL8 8 [(13,0)] = true := by decide +kernel
theorem c8_23 : chkG XL8 8 [(13,1)] = true := by decide +kernel
theorem c8_24 : chkG XL8 8 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c8_25 : chkG XL8 8 [(16,0)] = true := by decide +kernel

theorem row8 : ∀ v < 225, 8 + sz v ≤ 30 → chkV XL8 8 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))))))))))) (chkG_app c8_0 (chkG_app c8_1 (chkG_app c8_2 (chkG_app c8_3 (chkG_app c8_4 (chkG_app c8_5 (chkG_app c8_6 (chkG_app c8_7 (chkG_app c8_8 (chkG_app c8_9 (chkG_app c8_10 (chkG_app c8_11 (chkG_app c8_12 (chkG_app c8_13 (chkG_app c8_14 (chkG_app c8_15 (chkG_app c8_16 (chkG_app c8_17 (chkG_app c8_18 (chkG_app c8_19 (chkG_app c8_20 (chkG_app c8_21 (chkG_app c8_22 (chkG_app c8_23 (chkG_app c8_24 (c8_25)))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
