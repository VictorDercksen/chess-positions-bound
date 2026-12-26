import ChessBound.R5TableC4
/-! Check of the constants for 5 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 5
theorem x5_0 : [0,1,2,3,4,5].all (chkX PDt XL5 5) = true := by decide +kernel
theorem x5_1 : [6,7,8,9,10,11].all (chkX PDt XL5 5) = true := by decide +kernel
theorem x5_2 : [12,13,14,15,16].all (chkX PDt XL5 5) = true := by decide +kernel

theorem X5_ok : XOk XL5 5 := X_all (by decide) x5_0 x5_1 x5_2

theorem c5_0 : chkG XL5 5 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0)] = true := by decide +kernel
theorem c5_1 : chkG XL5 5 [(4,1),(4,2),(5,0)] = true := by decide +kernel
theorem c5_2 : chkG XL5 5 [(5,1),(5,2),(5,3)] = true := by decide +kernel
theorem c5_3 : chkG XL5 5 [(6,0),(6,1)] = true := by decide +kernel
theorem c5_4 : chkG XL5 5 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c5_5 : chkG XL5 5 [(7,0),(7,1)] = true := by decide +kernel
theorem c5_6 : chkG XL5 5 [(7,2),(7,3)] = true := by decide +kernel
theorem c5_7 : chkG XL5 5 [(7,4),(8,0)] = true := by decide +kernel
theorem c5_8 : chkG XL5 5 [(8,1),(8,2)] = true := by decide +kernel
theorem c5_9 : chkG XL5 5 [(8,3),(8,4)] = true := by decide +kernel
theorem c5_10 : chkG XL5 5 [(9,0),(9,1)] = true := by decide +kernel
theorem c5_11 : chkG XL5 5 [(9,2),(9,3)] = true := by decide +kernel
theorem c5_12 : chkG XL5 5 [(9,4),(10,0)] = true := by decide +kernel
theorem c5_13 : chkG XL5 5 [(10,1),(10,2)] = true := by decide +kernel
theorem c5_14 : chkG XL5 5 [(10,3),(10,4)] = true := by decide +kernel
theorem c5_15 : chkG XL5 5 [(11,0)] = true := by decide +kernel
theorem c5_16 : chkG XL5 5 [(11,1)] = true := by decide +kernel
theorem c5_17 : chkG XL5 5 [(11,2),(11,3)] = true := by decide +kernel
theorem c5_18 : chkG XL5 5 [(12,0)] = true := by decide +kernel
theorem c5_19 : chkG XL5 5 [(12,1)] = true := by decide +kernel
theorem c5_20 : chkG XL5 5 [(12,2)] = true := by decide +kernel
theorem c5_21 : chkG XL5 5 [(13,0)] = true := by decide +kernel
theorem c5_22 : chkG XL5 5 [(13,1)] = true := by decide +kernel
theorem c5_23 : chkG XL5 5 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c5_24 : chkG XL5 5 [(16,0)] = true := by decide +kernel

theorem row5 : ∀ v < 225, 5 + sz v ≤ 30 → chkV XL5 5 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0)] ++ ([(4,1),(4,2),(5,0)] ++ ([(5,1),(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)]))))))))))))))))))))))))) (chkG_app c5_0 (chkG_app c5_1 (chkG_app c5_2 (chkG_app c5_3 (chkG_app c5_4 (chkG_app c5_5 (chkG_app c5_6 (chkG_app c5_7 (chkG_app c5_8 (chkG_app c5_9 (chkG_app c5_10 (chkG_app c5_11 (chkG_app c5_12 (chkG_app c5_13 (chkG_app c5_14 (chkG_app c5_15 (chkG_app c5_16 (chkG_app c5_17 (chkG_app c5_18 (chkG_app c5_19 (chkG_app c5_20 (chkG_app c5_21 (chkG_app c5_22 (chkG_app c5_23 (c5_24))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
