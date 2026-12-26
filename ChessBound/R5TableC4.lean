import ChessBound.R5TableC3
/-! Check of the constants for 4 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 4
theorem x4_0 : [0,1,2,3,4,5].all (chkX PDt XL4 4) = true := by decide +kernel
theorem x4_1 : [6,7,8,9,10,11].all (chkX PDt XL4 4) = true := by decide +kernel
theorem x4_2 : [12,13,14,15,16].all (chkX PDt XL4 4) = true := by decide +kernel

theorem X4_ok : XOk XL4 4 := X_all (by decide) x4_0 x4_1 x4_2

theorem c4_0 : chkG XL4 4 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)] = true := by decide +kernel
theorem c4_1 : chkG XL4 4 [(4,2),(5,0),(5,1)] = true := by decide +kernel
theorem c4_2 : chkG XL4 4 [(5,2),(5,3),(6,0)] = true := by decide +kernel
theorem c4_3 : chkG XL4 4 [(6,1),(6,2),(6,3)] = true := by decide +kernel
theorem c4_4 : chkG XL4 4 [(6,4),(7,0),(7,1)] = true := by decide +kernel
theorem c4_5 : chkG XL4 4 [(7,2),(7,3)] = true := by decide +kernel
theorem c4_6 : chkG XL4 4 [(7,4),(8,0)] = true := by decide +kernel
theorem c4_7 : chkG XL4 4 [(8,1),(8,2)] = true := by decide +kernel
theorem c4_8 : chkG XL4 4 [(8,3),(8,4)] = true := by decide +kernel
theorem c4_9 : chkG XL4 4 [(9,0),(9,1)] = true := by decide +kernel
theorem c4_10 : chkG XL4 4 [(9,2),(9,3)] = true := by decide +kernel
theorem c4_11 : chkG XL4 4 [(9,4),(10,0)] = true := by decide +kernel
theorem c4_12 : chkG XL4 4 [(10,1),(10,2)] = true := by decide +kernel
theorem c4_13 : chkG XL4 4 [(10,3),(10,4)] = true := by decide +kernel
theorem c4_14 : chkG XL4 4 [(11,0)] = true := by decide +kernel
theorem c4_15 : chkG XL4 4 [(11,1)] = true := by decide +kernel
theorem c4_16 : chkG XL4 4 [(11,2),(11,3)] = true := by decide +kernel
theorem c4_17 : chkG XL4 4 [(12,0)] = true := by decide +kernel
theorem c4_18 : chkG XL4 4 [(12,1)] = true := by decide +kernel
theorem c4_19 : chkG XL4 4 [(12,2)] = true := by decide +kernel
theorem c4_20 : chkG XL4 4 [(13,0)] = true := by decide +kernel
theorem c4_21 : chkG XL4 4 [(13,1)] = true := by decide +kernel
theorem c4_22 : chkG XL4 4 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c4_23 : chkG XL4 4 [(16,0)] = true := by decide +kernel

theorem row4 : ∀ v < 225, 4 + sz v ≤ 30 → chkV XL4 4 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)] ++ ([(4,2),(5,0),(5,1)] ++ ([(5,2),(5,3),(6,0)] ++ ([(6,1),(6,2),(6,3)] ++ ([(6,4),(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))))))))) (chkG_app c4_0 (chkG_app c4_1 (chkG_app c4_2 (chkG_app c4_3 (chkG_app c4_4 (chkG_app c4_5 (chkG_app c4_6 (chkG_app c4_7 (chkG_app c4_8 (chkG_app c4_9 (chkG_app c4_10 (chkG_app c4_11 (chkG_app c4_12 (chkG_app c4_13 (chkG_app c4_14 (chkG_app c4_15 (chkG_app c4_16 (chkG_app c4_17 (chkG_app c4_18 (chkG_app c4_19 (chkG_app c4_20 (chkG_app c4_21 (chkG_app c4_22 (c4_23)))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
