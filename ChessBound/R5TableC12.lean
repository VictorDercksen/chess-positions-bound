import ChessBound.R5TableC11
/-! Check of the constants for 12 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 12
theorem x12_0 : [0,1,2,3,4,5].all (chkX PDt XL12 12) = true := by decide +kernel
theorem x12_1 : [6,7,8,9,10,11].all (chkX PDt XL12 12) = true := by decide +kernel
theorem x12_2 : [12,13,14,15,16].all (chkX PDt XL12 12) = true := by decide +kernel

theorem X12_ok : XOk XL12 12 := X_all (by decide) x12_0 x12_1 x12_2

theorem c12_0 : chkG XL12 12 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c12_1 : chkG XL12 12 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c12_2 : chkG XL12 12 [(5,0),(5,1)] = true := by decide +kernel
theorem c12_3 : chkG XL12 12 [(5,2),(5,3)] = true := by decide +kernel
theorem c12_4 : chkG XL12 12 [(6,0),(6,1)] = true := by decide +kernel
theorem c12_5 : chkG XL12 12 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c12_6 : chkG XL12 12 [(7,0),(7,1)] = true := by decide +kernel
theorem c12_7 : chkG XL12 12 [(7,2),(7,3)] = true := by decide +kernel
theorem c12_8 : chkG XL12 12 [(7,4),(8,0)] = true := by decide +kernel
theorem c12_9 : chkG XL12 12 [(8,1),(8,2)] = true := by decide +kernel
theorem c12_10 : chkG XL12 12 [(8,3),(8,4)] = true := by decide +kernel
theorem c12_11 : chkG XL12 12 [(9,0),(9,1)] = true := by decide +kernel
theorem c12_12 : chkG XL12 12 [(9,2),(9,3)] = true := by decide +kernel
theorem c12_13 : chkG XL12 12 [(9,4),(10,0)] = true := by decide +kernel
theorem c12_14 : chkG XL12 12 [(10,1),(10,2)] = true := by decide +kernel
theorem c12_15 : chkG XL12 12 [(10,3),(10,4)] = true := by decide +kernel
theorem c12_16 : chkG XL12 12 [(11,0)] = true := by decide +kernel
theorem c12_17 : chkG XL12 12 [(11,1)] = true := by decide +kernel
theorem c12_18 : chkG XL12 12 [(11,2),(11,3)] = true := by decide +kernel
theorem c12_19 : chkG XL12 12 [(12,0)] = true := by decide +kernel
theorem c12_20 : chkG XL12 12 [(12,1)] = true := by decide +kernel
theorem c12_21 : chkG XL12 12 [(12,2)] = true := by decide +kernel
theorem c12_22 : chkG XL12 12 [(13,0)] = true := by decide +kernel
theorem c12_23 : chkG XL12 12 [(13,1)] = true := by decide +kernel
theorem c12_24 : chkG XL12 12 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c12_25 : chkG XL12 12 [(16,0)] = true := by decide +kernel

theorem row12 : ∀ v < 225, 12 + sz v ≤ 30 → chkV XL12 12 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))))))))))) (chkG_app c12_0 (chkG_app c12_1 (chkG_app c12_2 (chkG_app c12_3 (chkG_app c12_4 (chkG_app c12_5 (chkG_app c12_6 (chkG_app c12_7 (chkG_app c12_8 (chkG_app c12_9 (chkG_app c12_10 (chkG_app c12_11 (chkG_app c12_12 (chkG_app c12_13 (chkG_app c12_14 (chkG_app c12_15 (chkG_app c12_16 (chkG_app c12_17 (chkG_app c12_18 (chkG_app c12_19 (chkG_app c12_20 (chkG_app c12_21 (chkG_app c12_22 (chkG_app c12_23 (chkG_app c12_24 (c12_25)))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
