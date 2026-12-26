import ChessBound.R5TablePD
/-! Check of the constants for 0 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 0
theorem x0_0 : [0,1,2,3,4,5].all (chkX PDt XL0 0) = true := by decide +kernel
theorem x0_1 : [6,7,8,9,10,11].all (chkX PDt XL0 0) = true := by decide +kernel
theorem x0_2 : [12,13,14,15,16].all (chkX PDt XL0 0) = true := by decide +kernel

theorem X0_ok : XOk XL0 0 := X_all (by decide) x0_0 x0_1 x0_2

theorem c0_0 : chkG XL0 0 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1),(4,2),(5,0),(5,1),(5,2),(5,3)] = true := by decide +kernel
theorem c0_1 : chkG XL0 0 [(6,0),(6,1),(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c0_2 : chkG XL0 0 [(7,0),(7,1),(7,2),(7,3)] = true := by decide +kernel
theorem c0_3 : chkG XL0 0 [(7,4),(8,0),(8,1)] = true := by decide +kernel
theorem c0_4 : chkG XL0 0 [(8,2),(8,3),(8,4)] = true := by decide +kernel
theorem c0_5 : chkG XL0 0 [(9,0),(9,1),(9,2)] = true := by decide +kernel
theorem c0_6 : chkG XL0 0 [(9,3),(9,4),(10,0)] = true := by decide +kernel
theorem c0_7 : chkG XL0 0 [(10,1),(10,2)] = true := by decide +kernel
theorem c0_8 : chkG XL0 0 [(10,3),(10,4),(11,0)] = true := by decide +kernel
theorem c0_9 : chkG XL0 0 [(11,1),(11,2)] = true := by decide +kernel
theorem c0_10 : chkG XL0 0 [(11,3),(12,0)] = true := by decide +kernel
theorem c0_11 : chkG XL0 0 [(12,1),(12,2)] = true := by decide +kernel
theorem c0_12 : chkG XL0 0 [(13,0),(13,1)] = true := by decide +kernel
theorem c0_13 : chkG XL0 0 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c0_14 : chkG XL0 0 [(16,0)] = true := by decide +kernel

theorem row0 : ∀ v < 225, 0 + sz v ≤ 30 → chkV XL0 0 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1),(4,2),(5,0),(5,1),(5,2),(5,3)] ++ ([(6,0),(6,1),(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1),(7,2),(7,3)] ++ ([(7,4),(8,0),(8,1)] ++ ([(8,2),(8,3),(8,4)] ++ ([(9,0),(9,1),(9,2)] ++ ([(9,3),(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4),(11,0)] ++ ([(11,1),(11,2)] ++ ([(11,3),(12,0)] ++ ([(12,1),(12,2)] ++ ([(13,0),(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)]))))))))))))))) (chkG_app c0_0 (chkG_app c0_1 (chkG_app c0_2 (chkG_app c0_3 (chkG_app c0_4 (chkG_app c0_5 (chkG_app c0_6 (chkG_app c0_7 (chkG_app c0_8 (chkG_app c0_9 (chkG_app c0_10 (chkG_app c0_11 (chkG_app c0_12 (chkG_app c0_13 (c0_14))))))))))))))) (by decide +kernel)

end Chess.R5.T
