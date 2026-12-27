import ChessBound.R5TableC16
/-! Check of the constants for 17 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 17
theorem x17_0 : [0,1,2,3,4,5].all (chkX PDt XL17 17) = true := by decide +kernel
theorem x17_1 : [6,7,8,9,10,11].all (chkX PDt XL17 17) = true := by decide +kernel
theorem x17_2 : [12,13,14,15,16].all (chkX PDt XL17 17) = true := by decide +kernel

theorem X17_ok : XOk XL17 17 := X_all (by decide) x17_0 x17_1 x17_2

theorem c17_0 : chkG XL17 17 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c17_1 : chkG XL17 17 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c17_2 : chkG XL17 17 [(5,0),(5,1)] = true := by decide +kernel
theorem c17_3 : chkG XL17 17 [(5,2),(5,3)] = true := by decide +kernel
theorem c17_4 : chkG XL17 17 [(6,0),(6,1)] = true := by decide +kernel
theorem c17_5 : chkG XL17 17 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c17_6 : chkG XL17 17 [(7,0),(7,1)] = true := by decide +kernel
theorem c17_7 : chkG XL17 17 [(7,2),(7,3)] = true := by decide +kernel
theorem c17_8 : chkG XL17 17 [(7,4),(8,0)] = true := by decide +kernel
theorem c17_9 : chkG XL17 17 [(8,1),(8,2)] = true := by decide +kernel
theorem c17_10 : chkG XL17 17 [(8,3),(8,4)] = true := by decide +kernel
theorem c17_11 : chkG XL17 17 [(9,0),(9,1)] = true := by decide +kernel
theorem c17_12 : chkG XL17 17 [(9,2),(9,3)] = true := by decide +kernel
theorem c17_13 : chkG XL17 17 [(9,4),(10,0)] = true := by decide +kernel
theorem c17_14 : chkG XL17 17 [(10,1),(10,2)] = true := by decide +kernel
theorem c17_15 : chkG XL17 17 [(10,3),(10,4)] = true := by decide +kernel
theorem c17_16 : chkG XL17 17 [(11,0)] = true := by decide +kernel
theorem c17_17 : chkG XL17 17 [(11,1)] = true := by decide +kernel
theorem c17_18 : chkG XL17 17 [(11,2),(11,3)] = true := by decide +kernel
theorem c17_19 : chkG XL17 17 [(12,0)] = true := by decide +kernel
theorem c17_20 : chkG XL17 17 [(12,1)] = true := by decide +kernel
theorem c17_21 : chkG XL17 17 [(12,2)] = true := by decide +kernel
theorem c17_22 : chkG XL17 17 [(13,0)] = true := by decide +kernel
theorem c17_23 : chkG XL17 17 [(13,1)] = true := by decide +kernel

theorem row17 : ∀ v < 225, 17 + sz v ≤ 30 → chkV XL17 17 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)])))))))))))))))))))))))) (chkG_app c17_0 (chkG_app c17_1 (chkG_app c17_2 (chkG_app c17_3 (chkG_app c17_4 (chkG_app c17_5 (chkG_app c17_6 (chkG_app c17_7 (chkG_app c17_8 (chkG_app c17_9 (chkG_app c17_10 (chkG_app c17_11 (chkG_app c17_12 (chkG_app c17_13 (chkG_app c17_14 (chkG_app c17_15 (chkG_app c17_16 (chkG_app c17_17 (chkG_app c17_18 (chkG_app c17_19 (chkG_app c17_20 (chkG_app c17_21 (chkG_app c17_22 (c17_23)))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
