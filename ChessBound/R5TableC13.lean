import ChessBound.R5TableC12
/-! Check of the constants for 13 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 13
theorem x13_0 : [0,1,2,3,4,5].all (chkX PDt XL13 13) = true := by decide +kernel
theorem x13_1 : [6,7,8,9,10,11].all (chkX PDt XL13 13) = true := by decide +kernel
theorem x13_2 : [12,13,14,15,16].all (chkX PDt XL13 13) = true := by decide +kernel

theorem X13_ok : XOk XL13 13 := X_all (by decide) x13_0 x13_1 x13_2

theorem c13_0 : chkG XL13 13 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c13_1 : chkG XL13 13 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c13_2 : chkG XL13 13 [(5,0),(5,1)] = true := by decide +kernel
theorem c13_3 : chkG XL13 13 [(5,2),(5,3)] = true := by decide +kernel
theorem c13_4 : chkG XL13 13 [(6,0),(6,1)] = true := by decide +kernel
theorem c13_5 : chkG XL13 13 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c13_6 : chkG XL13 13 [(7,0),(7,1)] = true := by decide +kernel
theorem c13_7 : chkG XL13 13 [(7,2),(7,3)] = true := by decide +kernel
theorem c13_8 : chkG XL13 13 [(7,4),(8,0)] = true := by decide +kernel
theorem c13_9 : chkG XL13 13 [(8,1),(8,2)] = true := by decide +kernel
theorem c13_10 : chkG XL13 13 [(8,3),(8,4)] = true := by decide +kernel
theorem c13_11 : chkG XL13 13 [(9,0),(9,1)] = true := by decide +kernel
theorem c13_12 : chkG XL13 13 [(9,2),(9,3)] = true := by decide +kernel
theorem c13_13 : chkG XL13 13 [(9,4),(10,0)] = true := by decide +kernel
theorem c13_14 : chkG XL13 13 [(10,1),(10,2)] = true := by decide +kernel
theorem c13_15 : chkG XL13 13 [(10,3),(10,4)] = true := by decide +kernel
theorem c13_16 : chkG XL13 13 [(11,0)] = true := by decide +kernel
theorem c13_17 : chkG XL13 13 [(11,1)] = true := by decide +kernel
theorem c13_18 : chkG XL13 13 [(11,2),(11,3)] = true := by decide +kernel
theorem c13_19 : chkG XL13 13 [(12,0)] = true := by decide +kernel
theorem c13_20 : chkG XL13 13 [(12,1)] = true := by decide +kernel
theorem c13_21 : chkG XL13 13 [(12,2)] = true := by decide +kernel
theorem c13_22 : chkG XL13 13 [(13,0)] = true := by decide +kernel
theorem c13_23 : chkG XL13 13 [(13,1)] = true := by decide +kernel
theorem c13_24 : chkG XL13 13 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c13_25 : chkG XL13 13 [(16,0)] = true := by decide +kernel

theorem row13 : ∀ v < 225, 13 + sz v ≤ 30 → chkV XL13 13 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))))))))))) (chkG_app c13_0 (chkG_app c13_1 (chkG_app c13_2 (chkG_app c13_3 (chkG_app c13_4 (chkG_app c13_5 (chkG_app c13_6 (chkG_app c13_7 (chkG_app c13_8 (chkG_app c13_9 (chkG_app c13_10 (chkG_app c13_11 (chkG_app c13_12 (chkG_app c13_13 (chkG_app c13_14 (chkG_app c13_15 (chkG_app c13_16 (chkG_app c13_17 (chkG_app c13_18 (chkG_app c13_19 (chkG_app c13_20 (chkG_app c13_21 (chkG_app c13_22 (chkG_app c13_23 (chkG_app c13_24 (c13_25)))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
