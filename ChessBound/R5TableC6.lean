import ChessBound.R5TableC5
/-! Check of the constants for 6 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 6
theorem x6_0 : [0,1,2,3,4,5].all (chkX PDt XL6 6) = true := by decide +kernel
theorem x6_1 : [6,7,8,9,10,11].all (chkX PDt XL6 6) = true := by decide +kernel
theorem x6_2 : [12,13,14,15,16].all (chkX PDt XL6 6) = true := by decide +kernel

theorem X6_ok : XOk XL6 6 := X_all (by decide) x6_0 x6_1 x6_2

theorem c6_0 : chkG XL6 6 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0)] = true := by decide +kernel
theorem c6_1 : chkG XL6 6 [(4,1),(4,2),(5,0)] = true := by decide +kernel
theorem c6_2 : chkG XL6 6 [(5,1),(5,2),(5,3)] = true := by decide +kernel
theorem c6_3 : chkG XL6 6 [(6,0),(6,1)] = true := by decide +kernel
theorem c6_4 : chkG XL6 6 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c6_5 : chkG XL6 6 [(7,0),(7,1)] = true := by decide +kernel
theorem c6_6 : chkG XL6 6 [(7,2),(7,3)] = true := by decide +kernel
theorem c6_7 : chkG XL6 6 [(7,4),(8,0)] = true := by decide +kernel
theorem c6_8 : chkG XL6 6 [(8,1),(8,2)] = true := by decide +kernel
theorem c6_9 : chkG XL6 6 [(8,3),(8,4)] = true := by decide +kernel
theorem c6_10 : chkG XL6 6 [(9,0),(9,1)] = true := by decide +kernel
theorem c6_11 : chkG XL6 6 [(9,2),(9,3)] = true := by decide +kernel
theorem c6_12 : chkG XL6 6 [(9,4),(10,0)] = true := by decide +kernel
theorem c6_13 : chkG XL6 6 [(10,1),(10,2)] = true := by decide +kernel
theorem c6_14 : chkG XL6 6 [(10,3),(10,4)] = true := by decide +kernel
theorem c6_15 : chkG XL6 6 [(11,0)] = true := by decide +kernel
theorem c6_16 : chkG XL6 6 [(11,1)] = true := by decide +kernel
theorem c6_17 : chkG XL6 6 [(11,2),(11,3)] = true := by decide +kernel
theorem c6_18 : chkG XL6 6 [(12,0)] = true := by decide +kernel
theorem c6_19 : chkG XL6 6 [(12,1)] = true := by decide +kernel
theorem c6_20 : chkG XL6 6 [(12,2)] = true := by decide +kernel
theorem c6_21 : chkG XL6 6 [(13,0)] = true := by decide +kernel
theorem c6_22 : chkG XL6 6 [(13,1)] = true := by decide +kernel
theorem c6_23 : chkG XL6 6 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c6_24 : chkG XL6 6 [(16,0)] = true := by decide +kernel

theorem row6 : ∀ v < 225, 6 + sz v ≤ 30 → chkV XL6 6 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0)] ++ ([(4,1),(4,2),(5,0)] ++ ([(5,1),(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)]))))))))))))))))))))))))) (chkG_app c6_0 (chkG_app c6_1 (chkG_app c6_2 (chkG_app c6_3 (chkG_app c6_4 (chkG_app c6_5 (chkG_app c6_6 (chkG_app c6_7 (chkG_app c6_8 (chkG_app c6_9 (chkG_app c6_10 (chkG_app c6_11 (chkG_app c6_12 (chkG_app c6_13 (chkG_app c6_14 (chkG_app c6_15 (chkG_app c6_16 (chkG_app c6_17 (chkG_app c6_18 (chkG_app c6_19 (chkG_app c6_20 (chkG_app c6_21 (chkG_app c6_22 (chkG_app c6_23 (c6_24))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
