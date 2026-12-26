import ChessBound.R5TableC22
/-! Check of the constants for 23 officers without a class at `D`'s king (generated). -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

mkX 23
theorem x23_0 : [0,1,2,3,4,5].all (chkX PDt XL23 23) = true := by decide +kernel
theorem x23_1 : [6,7,8,9,10,11].all (chkX PDt XL23 23) = true := by decide +kernel
theorem x23_2 : [12,13,14,15,16].all (chkX PDt XL23 23) = true := by decide +kernel

theorem X23_ok : XOk XL23 23 := X_all (by decide) x23_0 x23_1 x23_2

theorem c23_0 : chkG XL23 23 [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] = true := by decide +kernel
theorem c23_1 : chkG XL23 23 [(4,0),(4,1),(4,2)] = true := by decide +kernel
theorem c23_2 : chkG XL23 23 [(5,0),(5,1)] = true := by decide +kernel
theorem c23_3 : chkG XL23 23 [(5,2),(5,3)] = true := by decide +kernel
theorem c23_4 : chkG XL23 23 [(6,0),(6,1)] = true := by decide +kernel
theorem c23_5 : chkG XL23 23 [(6,2),(6,3),(6,4)] = true := by decide +kernel
theorem c23_6 : chkG XL23 23 [(7,0),(7,1)] = true := by decide +kernel
theorem c23_7 : chkG XL23 23 [(7,2),(7,3)] = true := by decide +kernel
theorem c23_8 : chkG XL23 23 [(7,4)] = true := by decide +kernel

theorem row23 : ∀ v < 225, 23 + sz v ≤ 30 → chkV XL23 23 (sz v) v = true :=
  chkG_ok (qs := [(0,0),(1,0),(2,0),(2,1),(3,0),(3,1)] ++ ([(4,0),(4,1),(4,2)] ++ ([(5,0),(5,1)] ++ ([(5,2),(5,3)] ++ ([(6,0),(6,1)] ++ ([(6,2),(6,3),(6,4)] ++ ([(7,0),(7,1)] ++ ([(7,2),(7,3)] ++ ([(7,4)]))))))))) (chkG_app c23_0 (chkG_app c23_1 (chkG_app c23_2 (chkG_app c23_3 (chkG_app c23_4 (chkG_app c23_5 (chkG_app c23_6 (chkG_app c23_7 (c23_8))))))))) (by decide +kernel)

end Chess.R5.T
