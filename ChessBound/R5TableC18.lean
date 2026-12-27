import ChessBound.R5TableC17
/-! Check of the constants for 18 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 18
theorem x18_0 : [0,1,2,3,4,5].all (chkX PDt XL18 18) = true := by decide +kernel
theorem x18_1 : [6,7,8,9,10,11].all (chkX PDt XL18 18) = true := by decide +kernel
theorem x18_2 : [12,13,14,15,16].all (chkX PDt XL18 18) = true := by decide +kernel

theorem X18_ok : XOk XL18 18 := X_all (by decide) x18_0 x18_1 x18_2

theorem c18_0 : chkG XL18 18 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c18_1 : chkG XL18 18 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c18_2 : chkG XL18 18 [(5,0),(5,1)] = true := by decide +kernel
theorem c18_3 : chkG XL18 18 [(5,2),(5,3)] = true := by decide +kernel
theorem c18_4 : chkG XL18 18 [(6,0),(6,1)] = true := by decide +kernel
theorem c18_5 : chkG XL18 18 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c18_6 : chkG XL18 18 [(7,0),(7,1)] = true := by decide +kernel
theorem c18_7 : chkG XL18 18 [(7,2),(7,3)] = true := by decide +kernel
theorem c18_8 : chkG XL18 18 [(7,4),(8,0)] = true := by decide +kernel
theorem c18_9 : chkG XL18 18 [(8,1),(8,2)] = true := by decide +kernel
theorem c18_10 : chkG XL18 18 [(8,3),(8,4)] = true := by decide +kernel
theorem c18_11 : chkG XL18 18 [(9,0),(9,1)] = true := by decide +kernel
theorem c18_12 : chkG XL18 18 [(9,2),(9,3)] = true := by decide +kernel
theorem c18_13 : chkG XL18 18 [(9,4),(10,0)] = true := by decide +kernel
theorem c18_14 : chkG XL18 18 [(10,1),(10,2)] = true := by decide +kernel
theorem c18_15 : chkG XL18 18 [(10,3),(10,4)] = true := by decide +kernel
theorem c18_16 : chkG XL18 18 [(11,0)] = true := by decide +kernel
theorem c18_17 : chkG XL18 18 [(11,1)] = true := by decide +kernel
theorem c18_18 : chkG XL18 18 [(11,2),(11,3)] = true := by decide +kernel
theorem c18_19 : chkG XL18 18 [(12,0)] = true := by decide +kernel
theorem c18_20 : chkG XL18 18 [(12,1)] = true := by decide +kernel
theorem c18_21 : chkG XL18 18 [(12,2)] = true := by decide +kernel

theorem row18 : ∀ v < 225, 18 + sz v ≤ 30 → chkV XL18 18 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)])))))))))))))))))))))) (chkG_app c18_0 (chkG_app c18_1 (chkG_app c18_2 (chkG_app c18_3 (chkG_app c18_4 (chkG_app c18_5 (chkG_app c18_6 (chkG_app c18_7 (chkG_app c18_8 (chkG_app c18_9 (chkG_app c18_10 (chkG_app c18_11 (chkG_app c18_12 (chkG_app c18_13 (chkG_app c18_14 (chkG_app c18_15 (chkG_app c18_16 (chkG_app c18_17 (chkG_app c18_18 (chkG_app c18_19 (chkG_app c18_20 (c18_21)))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
