import ChessBound.R5TableC18
/-! Check of the constants for 19 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 19
theorem x19_0 : [0,1,2,3,4,5].all (chkX PDt XL19 19) = true := by decide +kernel
theorem x19_1 : [6,7,8,9,10,11].all (chkX PDt XL19 19) = true := by decide +kernel
theorem x19_2 : [12,13,14,15,16].all (chkX PDt XL19 19) = true := by decide +kernel

theorem X19_ok : XOk XL19 19 := X_all (by decide) x19_0 x19_1 x19_2

theorem c19_0 : chkG XL19 19 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c19_1 : chkG XL19 19 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c19_2 : chkG XL19 19 [(5,0),(5,1)] = true := by decide +kernel
theorem c19_3 : chkG XL19 19 [(5,2),(5,3)] = true := by decide +kernel
theorem c19_4 : chkG XL19 19 [(6,0),(6,1)] = true := by decide +kernel
theorem c19_5 : chkG XL19 19 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c19_6 : chkG XL19 19 [(7,0),(7,1)] = true := by decide +kernel
theorem c19_7 : chkG XL19 19 [(7,2),(7,3)] = true := by decide +kernel
theorem c19_8 : chkG XL19 19 [(7,4),(8,0)] = true := by decide +kernel
theorem c19_9 : chkG XL19 19 [(8,1),(8,2)] = true := by decide +kernel
theorem c19_10 : chkG XL19 19 [(8,3),(8,4)] = true := by decide +kernel
theorem c19_11 : chkG XL19 19 [(9,0),(9,1)] = true := by decide +kernel
theorem c19_12 : chkG XL19 19 [(9,2),(9,3)] = true := by decide +kernel
theorem c19_13 : chkG XL19 19 [(9,4),(10,0)] = true := by decide +kernel
theorem c19_14 : chkG XL19 19 [(10,1),(10,2)] = true := by decide +kernel
theorem c19_15 : chkG XL19 19 [(10,3),(10,4)] = true := by decide +kernel
theorem c19_16 : chkG XL19 19 [(11,0)] = true := by decide +kernel
theorem c19_17 : chkG XL19 19 [(11,1)] = true := by decide +kernel
theorem c19_18 : chkG XL19 19 [(11,2),(11,3)] = true := by decide +kernel

theorem row19 : ∀ v < 225, 19 + sz v ≤ 30 → chkV XL19 19 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)]))))))))))))))))))) (chkG_app c19_0 (chkG_app c19_1 (chkG_app c19_2 (chkG_app c19_3 (chkG_app c19_4 (chkG_app c19_5 (chkG_app c19_6 (chkG_app c19_7 (chkG_app c19_8 (chkG_app c19_9 (chkG_app c19_10 (chkG_app c19_11 (chkG_app c19_12 (chkG_app c19_13 (chkG_app c19_14 (chkG_app c19_15 (chkG_app c19_16 (chkG_app c19_17 (c19_18))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
