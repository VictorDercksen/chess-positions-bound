import ChessBound.R5TableC8
/-! Check of the constants for 9 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 9
theorem x9_0 : [0,1,2,3,4,5].all (chkX PDt XL9 9) = true := by decide +kernel
theorem x9_1 : [6,7,8,9,10,11].all (chkX PDt XL9 9) = true := by decide +kernel
theorem x9_2 : [12,13,14,15,16].all (chkX PDt XL9 9) = true := by decide +kernel

theorem X9_ok : XOk XL9 9 := X_all (by decide) x9_0 x9_1 x9_2

theorem c9_0 : chkG XL9 9 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c9_1 : chkG XL9 9 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c9_2 : chkG XL9 9 [(5,0),(5,1)] = true := by decide +kernel
theorem c9_3 : chkG XL9 9 [(5,2),(5,3)] = true := by decide +kernel
theorem c9_4 : chkG XL9 9 [(6,0),(6,1)] = true := by decide +kernel
theorem c9_5 : chkG XL9 9 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c9_6 : chkG XL9 9 [(7,0),(7,1)] = true := by decide +kernel
theorem c9_7 : chkG XL9 9 [(7,2),(7,3)] = true := by decide +kernel
theorem c9_8 : chkG XL9 9 [(7,4),(8,0)] = true := by decide +kernel
theorem c9_9 : chkG XL9 9 [(8,1),(8,2)] = true := by decide +kernel
theorem c9_10 : chkG XL9 9 [(8,3),(8,4)] = true := by decide +kernel
theorem c9_11 : chkG XL9 9 [(9,0),(9,1)] = true := by decide +kernel
theorem c9_12 : chkG XL9 9 [(9,2),(9,3)] = true := by decide +kernel
theorem c9_13 : chkG XL9 9 [(9,4),(10,0)] = true := by decide +kernel
theorem c9_14 : chkG XL9 9 [(10,1),(10,2)] = true := by decide +kernel
theorem c9_15 : chkG XL9 9 [(10,3),(10,4)] = true := by decide +kernel
theorem c9_16 : chkG XL9 9 [(11,0)] = true := by decide +kernel
theorem c9_17 : chkG XL9 9 [(11,1)] = true := by decide +kernel
theorem c9_18 : chkG XL9 9 [(11,2),(11,3)] = true := by decide +kernel
theorem c9_19 : chkG XL9 9 [(12,0)] = true := by decide +kernel
theorem c9_20 : chkG XL9 9 [(12,1)] = true := by decide +kernel
theorem c9_21 : chkG XL9 9 [(12,2)] = true := by decide +kernel
theorem c9_22 : chkG XL9 9 [(13,0)] = true := by decide +kernel
theorem c9_23 : chkG XL9 9 [(13,1)] = true := by decide +kernel
theorem c9_24 : chkG XL9 9 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c9_25 : chkG XL9 9 [(16,0)] = true := by decide +kernel

theorem row9 : ∀ v < 225, 9 + sz v ≤ 30 → chkV XL9 9 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))))))))))) (chkG_app c9_0 (chkG_app c9_1 (chkG_app c9_2 (chkG_app c9_3 (chkG_app c9_4 (chkG_app c9_5 (chkG_app c9_6 (chkG_app c9_7 (chkG_app c9_8 (chkG_app c9_9 (chkG_app c9_10 (chkG_app c9_11 (chkG_app c9_12 (chkG_app c9_13 (chkG_app c9_14 (chkG_app c9_15 (chkG_app c9_16 (chkG_app c9_17 (chkG_app c9_18 (chkG_app c9_19 (chkG_app c9_20 (chkG_app c9_21 (chkG_app c9_22 (chkG_app c9_23 (chkG_app c9_24 (c9_25)))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
