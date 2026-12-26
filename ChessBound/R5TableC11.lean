import ChessBound.R5TableC10
/-! Check of the constants for 11 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 11
theorem x11_0 : [0,1,2,3,4,5].all (chkX PDt XL11 11) = true := by decide +kernel
theorem x11_1 : [6,7,8,9,10,11].all (chkX PDt XL11 11) = true := by decide +kernel
theorem x11_2 : [12,13,14,15,16].all (chkX PDt XL11 11) = true := by decide +kernel

theorem X11_ok : XOk XL11 11 := X_all (by decide) x11_0 x11_1 x11_2

theorem c11_0 : chkG XL11 11 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c11_1 : chkG XL11 11 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c11_2 : chkG XL11 11 [(5,0),(5,1)] = true := by decide +kernel
theorem c11_3 : chkG XL11 11 [(5,2),(5,3)] = true := by decide +kernel
theorem c11_4 : chkG XL11 11 [(6,0),(6,1)] = true := by decide +kernel
theorem c11_5 : chkG XL11 11 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c11_6 : chkG XL11 11 [(7,0),(7,1)] = true := by decide +kernel
theorem c11_7 : chkG XL11 11 [(7,2),(7,3)] = true := by decide +kernel
theorem c11_8 : chkG XL11 11 [(7,4),(8,0)] = true := by decide +kernel
theorem c11_9 : chkG XL11 11 [(8,1),(8,2)] = true := by decide +kernel
theorem c11_10 : chkG XL11 11 [(8,3),(8,4)] = true := by decide +kernel
theorem c11_11 : chkG XL11 11 [(9,0),(9,1)] = true := by decide +kernel
theorem c11_12 : chkG XL11 11 [(9,2),(9,3)] = true := by decide +kernel
theorem c11_13 : chkG XL11 11 [(9,4),(10,0)] = true := by decide +kernel
theorem c11_14 : chkG XL11 11 [(10,1),(10,2)] = true := by decide +kernel
theorem c11_15 : chkG XL11 11 [(10,3),(10,4)] = true := by decide +kernel
theorem c11_16 : chkG XL11 11 [(11,0)] = true := by decide +kernel
theorem c11_17 : chkG XL11 11 [(11,1)] = true := by decide +kernel
theorem c11_18 : chkG XL11 11 [(11,2),(11,3)] = true := by decide +kernel
theorem c11_19 : chkG XL11 11 [(12,0)] = true := by decide +kernel
theorem c11_20 : chkG XL11 11 [(12,1)] = true := by decide +kernel
theorem c11_21 : chkG XL11 11 [(12,2)] = true := by decide +kernel
theorem c11_22 : chkG XL11 11 [(13,0)] = true := by decide +kernel
theorem c11_23 : chkG XL11 11 [(13,1)] = true := by decide +kernel
theorem c11_24 : chkG XL11 11 [(14,0),(14,1),(15,0)] = true := by decide +kernel
theorem c11_25 : chkG XL11 11 [(16,0)] = true := by decide +kernel

theorem row11 : ∀ v < 225, 11 + sz v ≤ 30 → chkV XL11 11 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4),(8,0)] ++ ([(8,1),(8,2)] ++ ([(8,3),(8,4)] ++ ([(9,0),(9,1)] ++ ([(9,2),(9,3)] ++ ([(9,4),(10,0)] ++ ([(10,1),(10,2)] ++ ([(10,3),(10,4)] ++ ([(11,0)] ++ ([(11,1)] ++ ([(11,2),(11,3)] ++ ([(12,0)] ++ ([(12,1)] ++ ([(12,2)] ++ ([(13,0)] ++ ([(13,1)] ++ ([(14,0),(14,1),(15,0)] ++ ([(16,0)])))))))))))))))))))))))))) (chkG_app c11_0 (chkG_app c11_1 (chkG_app c11_2 (chkG_app c11_3 (chkG_app c11_4 (chkG_app c11_5 (chkG_app c11_6 (chkG_app c11_7 (chkG_app c11_8 (chkG_app c11_9 (chkG_app c11_10 (chkG_app c11_11 (chkG_app c11_12 (chkG_app c11_13 (chkG_app c11_14 (chkG_app c11_15 (chkG_app c11_16 (chkG_app c11_17 (chkG_app c11_18 (chkG_app c11_19 (chkG_app c11_20 (chkG_app c11_21 (chkG_app c11_22 (chkG_app c11_23 (chkG_app c11_24 (c11_25)))))))))))))))))))))))))) (by decide +kernel)

end Chess.R5.T
