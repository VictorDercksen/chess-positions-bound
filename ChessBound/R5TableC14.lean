import ChessBound.R5TableC13
/-! Check of the constants for 14 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 14
theorem x14_0 : [0,1,2,3,4,5].all (chkX PDt XL14 14) = true := by decide +kernel
theorem x14_1 : [6,7,8,9,10,11].all (chkX PDt XL14 14) = true := by decide +kernel
theorem x14_2 : [12,13,14,15,16].all (chkX PDt XL14 14) = true := by decide +kernel

theorem X14_ok : XOk XL14 14 := X_all (by decide) x14_0 x14_1 x14_2

theorem c14_0 : chkG XL14 14 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c14_1 : chkG XL14 14 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c14_2 : chkG XL14 14 [(5,0),(5,1)] = true := by decide +kernel
theorem c14_3 : chkG XL14 14 [(5,2),(5,3)] = true := by decide +kernel
theorem c14_4 : chkG XL14 14 [(6,0),(6,1)] = true := by decide +kernel
theorem c14_5 : chkG XL14 14 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c14_6 : chkG XL14 14 [(7,0),(7,1)] = true := by decide +kernel
theorem c14_7 : chkG XL14 14 [(7,2),(7,3)] = true := by decide +kernel
theorem c14_8 : chkG XL14 14 [(7,4),(8,0)] = true := by decide +kernel
theorem c14_9 : chkG XL14 14 [(8,1),(8,2)] = true := by decide +kernel
theorem c14_10 : chkG XL14 14 [(8,3),(8,4)] = true := by decide +kernel
theorem c14_11 : chkG XL14 14 [(9,0),(9,1)] = true := by decide +kernel
theorem c14_12 : chkG XL14 14 [(9,2),(9,3)] = true := by decide +kernel
theorem c14_13 : chkG XL14 14 [(9,4),(10,0)] = true := by decide +kernel
theorem c14_14 : chkG XL14 14 [(10,1),(10,2)] = true := by decide +kernel
theorem c14_15 : chkG XL14 14 [(10,3),(10,4)] = true := by decide +kernel
theorem c14_16 : chkG XL14 14 [(11,0)] = true := by decide +kernel
theorem c14_17 : chkG XL14 14 [(11,1)] = true := by decide +kernel
theorem c14_18 : chkG XL14 14 [(11,2),(11,3)] = true := by decide +kernel
theorem c14_19 : chkG XL14 14 [(12,0)] = true := by decide +kernel
theorem c14_20 : chkG XL14 14 [(12,1)] = true := by decide +kernel
theorem c14_21 : chkG XL14 14 [(12,2)] = true := by decide +kernel
theorem c14_22 : chkG XL14 14 [(13,0)] = true := by decide +kernel
theorem c14_23 : chkG XL14 14 [(13,1)] = true := by decide +kernel
theorem c14_24 : chkG XL14 14 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c14_25 : chkG XL14 14 [(16,0)] = true := by decide +kernel

theorem row14 : ∀ v < 225, 14 + sz v ≤ 30 → chkV XL14 14 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))))))))))) (chkG_app c14_0 (chkG_app c14_1 (chkG_app c14_2 (chkG_app c14_3 (chkG_app c14_4 (chkG_app c14_5 (chkG_app c14_6 (chkG_app c14_7 (chkG_app c14_8 (chkG_app c14_9 (chkG_app c14_10 (chkG_app c14_11 (chkG_app c14_12 (chkG_app c14_13 (chkG_app c14_14 (chkG_app c14_15 (chkG_app c14_16 (chkG_app c14_17 (chkG_app c14_18 (chkG_app c14_19 (chkG_app c14_20 (chkG_app c14_21 (chkG_app c14_22 (chkG_app c14_23 (chkG_app c14_24 (c14_25)))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
