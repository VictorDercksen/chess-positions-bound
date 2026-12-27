import ChessBound.R5TableC6
/-! Check of the constants for 7 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 7
theorem x7_0 : [0,1,2,3,4,5].all (chkX PDt XL7 7) = true := by decide +kernel
theorem x7_1 : [6,7,8,9,10,11].all (chkX PDt XL7 7) = true := by decide +kernel
theorem x7_2 : [12,13,14,15,16].all (chkX PDt XL7 7) = true := by decide +kernel

theorem X7_ok : XOk XL7 7 := X_all (by decide) x7_0 x7_1 x7_2

theorem c7_0 : chkG XL7 7 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c7_1 : chkG XL7 7 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c7_2 : chkG XL7 7 [(5,0),(5,1)] = true := by decide +kernel
theorem c7_3 : chkG XL7 7 [(5,2),(5,3)] = true := by decide +kernel
theorem c7_4 : chkG XL7 7 [(6,0),(6,1)] = true := by decide +kernel
theorem c7_5 : chkG XL7 7 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c7_6 : chkG XL7 7 [(7,0),(7,1)] = true := by decide +kernel
theorem c7_7 : chkG XL7 7 [(7,2),(7,3)] = true := by decide +kernel
theorem c7_8 : chkG XL7 7 [(7,4),(8,0)] = true := by decide +kernel
theorem c7_9 : chkG XL7 7 [(8,1),(8,2)] = true := by decide +kernel
theorem c7_10 : chkG XL7 7 [(8,3),(8,4)] = true := by decide +kernel
theorem c7_11 : chkG XL7 7 [(9,0),(9,1)] = true := by decide +kernel
theorem c7_12 : chkG XL7 7 [(9,2),(9,3)] = true := by decide +kernel
theorem c7_13 : chkG XL7 7 [(9,4),(10,0)] = true := by decide +kernel
theorem c7_14 : chkG XL7 7 [(10,1),(10,2)] = true := by decide +kernel
theorem c7_15 : chkG XL7 7 [(10,3),(10,4)] = true := by decide +kernel
theorem c7_16 : chkG XL7 7 [(11,0)] = true := by decide +kernel
theorem c7_17 : chkG XL7 7 [(11,1)] = true := by decide +kernel
theorem c7_18 : chkG XL7 7 [(11,2),(11,3)] = true := by decide +kernel
theorem c7_19 : chkG XL7 7 [(12,0)] = true := by decide +kernel
theorem c7_20 : chkG XL7 7 [(12,1)] = true := by decide +kernel
theorem c7_21 : chkG XL7 7 [(12,2)] = true := by decide +kernel
theorem c7_22 : chkG XL7 7 [(13,0)] = true := by decide +kernel
theorem c7_23 : chkG XL7 7 [(13,1)] = true := by decide +kernel
theorem c7_24 : chkG XL7 7 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c7_25 : chkG XL7 7 [(16,0)] = true := by decide +kernel

theorem row7 : ∀ v < 225, 7 + sz v ≤ 30 → chkV XL7 7 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))))))))))) (chkG_app c7_0 (chkG_app c7_1 (chkG_app c7_2 (chkG_app c7_3 (chkG_app c7_4 (chkG_app c7_5 (chkG_app c7_6 (chkG_app c7_7 (chkG_app c7_8 (chkG_app c7_9 (chkG_app c7_10 (chkG_app c7_11 (chkG_app c7_12 (chkG_app c7_13 (chkG_app c7_14 (chkG_app c7_15 (chkG_app c7_16 (chkG_app c7_17 (chkG_app c7_18 (chkG_app c7_19 (chkG_app c7_20 (chkG_app c7_21 (chkG_app c7_22 (chkG_app c7_23 (chkG_app c7_24 (c7_25)))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
