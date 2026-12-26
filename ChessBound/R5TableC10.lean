import ChessBound.R5TableC9
/-! Check of the constants for 10 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 10
theorem x10_0 : [0,1,2,3,4,5].all (chkX PDt XL10 10) = true := by decide +kernel
theorem x10_1 : [6,7,8,9,10,11].all (chkX PDt XL10 10) = true := by decide +kernel
theorem x10_2 : [12,13,14,15,16].all (chkX PDt XL10 10) = true := by decide +kernel

theorem X10_ok : XOk XL10 10 := X_all (by decide) x10_0 x10_1 x10_2

theorem c10_0 : chkG XL10 10 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c10_1 : chkG XL10 10 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c10_2 : chkG XL10 10 [(5,0),(5,1)] = true := by decide +kernel
theorem c10_3 : chkG XL10 10 [(5,2),(5,3)] = true := by decide +kernel
theorem c10_4 : chkG XL10 10 [(6,0),(6,1)] = true := by decide +kernel
theorem c10_5 : chkG XL10 10 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c10_6 : chkG XL10 10 [(7,0),(7,1)] = true := by decide +kernel
theorem c10_7 : chkG XL10 10 [(7,2),(7,3)] = true := by decide +kernel
theorem c10_8 : chkG XL10 10 [(7,4),(8,0)] = true := by decide +kernel
theorem c10_9 : chkG XL10 10 [(8,1),(8,2)] = true := by decide +kernel
theorem c10_10 : chkG XL10 10 [(8,3),(8,4)] = true := by decide +kernel
theorem c10_11 : chkG XL10 10 [(9,0),(9,1)] = true := by decide +kernel
theorem c10_12 : chkG XL10 10 [(9,2),(9,3)] = true := by decide +kernel
theorem c10_13 : chkG XL10 10 [(9,4),(10,0)] = true := by decide +kernel
theorem c10_14 : chkG XL10 10 [(10,1),(10,2)] = true := by decide +kernel
theorem c10_15 : chkG XL10 10 [(10,3),(10,4)] = true := by decide +kernel
theorem c10_16 : chkG XL10 10 [(11,0)] = true := by decide +kernel
theorem c10_17 : chkG XL10 10 [(11,1)] = true := by decide +kernel
theorem c10_18 : chkG XL10 10 [(11,2),(11,3)] = true := by decide +kernel
theorem c10_19 : chkG XL10 10 [(12,0)] = true := by decide +kernel
theorem c10_20 : chkG XL10 10 [(12,1)] = true := by decide +kernel
theorem c10_21 : chkG XL10 10 [(12,2)] = true := by decide +kernel
theorem c10_22 : chkG XL10 10 [(13,0)] = true := by decide +kernel
theorem c10_23 : chkG XL10 10 [(13,1)] = true := by decide +kernel
theorem c10_24 : chkG XL10 10 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c10_25 : chkG XL10 10 [(16,0)] = true := by decide +kernel

theorem row10 : ∀ v < 225, 10 + sz v ≤ 30 → chkV XL10 10 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))))))))))) (chkG_app c10_0 (chkG_app c10_1 (chkG_app c10_2 (chkG_app c10_3 (chkG_app c10_4 (chkG_app c10_5 (chkG_app c10_6 (chkG_app c10_7 (chkG_app c10_8 (chkG_app c10_9 (chkG_app c10_10 (chkG_app c10_11 (chkG_app c10_12 (chkG_app c10_13 (chkG_app c10_14 (chkG_app c10_15 (chkG_app c10_16 (chkG_app c10_17 (chkG_app c10_18 (chkG_app c10_19 (chkG_app c10_20 (chkG_app c10_21 (chkG_app c10_22 (chkG_app c10_23 (chkG_app c10_24 (c10_25)))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
