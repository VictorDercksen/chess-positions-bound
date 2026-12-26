import ChessBound.R5TableC20
/-! Check of the constants for 21 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 21
theorem x21_0 : [0,1,2,3,4,5].all (chkX PDt XL21 21) = true := by decide +kernel
theorem x21_1 : [6,7,8,9,10,11].all (chkX PDt XL21 21) = true := by decide +kernel
theorem x21_2 : [12,13,14,15,16].all (chkX PDt XL21 21) = true := by decide +kernel

theorem X21_ok : XOk XL21 21 := X_all (by decide) x21_0 x21_1 x21_2

theorem c21_0 : chkG XL21 21 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c21_1 : chkG XL21 21 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c21_2 : chkG XL21 21 [(5,0),(5,1)] = true := by decide +kernel
theorem c21_3 : chkG XL21 21 [(5,2),(5,3)] = true := by decide +kernel
theorem c21_4 : chkG XL21 21 [(6,0),(6,1)] = true := by decide +kernel
theorem c21_5 : chkG XL21 21 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c21_6 : chkG XL21 21 [(7,0),(7,1)] = true := by decide +kernel
theorem c21_7 : chkG XL21 21 [(7,2),(7,3)] = true := by decide +kernel
theorem c21_8 : chkG XL21 21 [(7,4),(8,0)] = true := by decide +kernel
theorem c21_9 : chkG XL21 21 [(8,1),(8,2)] = true := by decide +kernel
theorem c21_10 : chkG XL21 21 [(8,3),(8,4)] = true := by decide +kernel
theorem c21_11 : chkG XL21 21 [(9,0),(9,1)] = true := by decide +kernel
theorem c21_12 : chkG XL21 21 [(9,2),(9,3)] = true := by decide +kernel
theorem c21_13 : chkG XL21 21 [(9,4)] = true := by decide +kernel

theorem row21 : ∀ v < 225, 21 + sz v ≤ 30 → chkV XL21 21 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4)])))))))))))))) (chkG_app c21_0 (chkG_app c21_1 (chkG_app c21_2 (chkG_app c21_3 (chkG_app c21_4 (chkG_app c21_5 (chkG_app c21_6 (chkG_app c21_7 (chkG_app c21_8 (chkG_app c21_9 (chkG_app c21_10 (chkG_app c21_11 (chkG_app c21_12 (c21_13)))))))))))))) (by decide +kernel)

end Chess.R5.T
