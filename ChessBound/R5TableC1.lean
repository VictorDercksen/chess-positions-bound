import ChessBound.R5TableC0
/-! Check of the constants for 1 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 1
theorem x1_0 : [0,1,2,3,4,5].all (chkX PDt XL1 1) = true := by decide +kernel
theorem x1_1 : [6,7,8,9,10,11].all (chkX PDt XL1 1) = true := by decide +kernel
theorem x1_2 : [12,13,14,15,16].all (chkX PDt XL1 1) = true := by decide +kernel

theorem X1_ok : XOk XL1 1 := X_all (by decide) x1_0 x1_1 x1_2

theorem c1_0 : chkG XL1 1 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1),(4,2),(5,0)] = true := by decide +kernel
theorem c1_1 : chkG XL1 1 [(5,1),(5,2),(5,3),(6,0),(6,1)] = true := by decide +kernel
theorem c1_2 : chkG XL1 1 [(6,2),(6,3),(6,4),(7,0)] = true := by decide +kernel
theorem c1_3 : chkG XL1 1 [(7,1),(7,2),(7,3)] = true := by decide +kernel
theorem c1_4 : chkG XL1 1 [(7,4),(8,0),(8,1)] = true := by decide +kernel
theorem c1_5 : chkG XL1 1 [(8,2),(8,3),(8,4)] = true := by decide +kernel
theorem c1_6 : chkG XL1 1 [(9,0),(9,1)] = true := by decide +kernel
theorem c1_7 : chkG XL1 1 [(9,2),(9,3)] = true := by decide +kernel
theorem c1_8 : chkG XL1 1 [(9,4),(10,0)] = true := by decide +kernel
theorem c1_9 : chkG XL1 1 [(10,1),(10,2)] = true := by decide +kernel
theorem c1_10 : chkG XL1 1 [(10,3),(10,4)] = true := by decide +kernel
theorem c1_11 : chkG XL1 1 [(11,0),(11,1)] = true := by decide +kernel
theorem c1_12 : chkG XL1 1 [(11,2),(11,3)] = true := by decide +kernel
theorem c1_13 : chkG XL1 1 [(12,0),(12,1)] = true := by decide +kernel
theorem c1_14 : chkG XL1 1 [(12,2),(13,0)] = true := by decide +kernel
theorem c1_15 : chkG XL1 1 [(13,1)] = true := by decide +kernel
theorem c1_16 : chkG XL1 1 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c1_17 : chkG XL1 1 [(16,0)] = true := by decide +kernel

theorem row1 : ∀ v < 225, 1 + sz v ≤ 30 → chkV XL1 1 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1),(4,2),(5,0)] ++ ([(5,1),(5,2),(5,3),(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4),(7,0)] ++ ([(7,1),(7,2),(7,3)] ++ ([(7,4),(8,0),(8,1)] ++ ([(8,2),(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0),(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0),(12,1)] ++ ([(12,2),(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))) (chkG_app c1_0 (chkG_app c1_1 (chkG_app c1_2 (chkG_app c1_3 (chkG_app c1_4 (chkG_app c1_5 (chkG_app c1_6 (chkG_app c1_7 (chkG_app c1_8 (chkG_app c1_9 (chkG_app c1_10 (chkG_app c1_11 (chkG_app c1_12 (chkG_app c1_13 (chkG_app c1_14 (chkG_app c1_15 (chkG_app c1_16 (c1_17)))))))))))))))))) (by decide +kernel)

end Chess.R5.T
