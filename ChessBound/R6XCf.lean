import ChessBound.R6XCf0
import ChessBound.R6XCf1
import ChessBound.R6XCf2
/-!
# Exact constants: the coefficients `CF` with their check (all tables use them)
-/

namespace Chess.R5.T.Ex
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option Elab.async false

mkCFl

theorem CF_ok (u : Nat) (hu : u < 17) (b0 : Nat) (hb : b0 < 9) (h : b0 ≤ u) : chkCF CF u b0 = true := by
  match u, b0, hu, hb, h with
  | 0, 0, _, _, _ => exact CF_ok0_0
  | 0, b + 1, _, _, h => omega
  | 1, 0, _, _, _ => exact CF_ok1_0
  | 1, 1, _, _, _ => exact CF_ok1_1
  | 1, b + 2, _, _, h => omega
  | 2, 0, _, _, _ => exact CF_ok2_0
  | 2, 1, _, _, _ => exact CF_ok2_1
  | 2, 2, _, _, _ => exact CF_ok2_2
  | 2, b + 3, _, _, h => omega
  | 3, 0, _, _, _ => exact CF_ok3_0
  | 3, 1, _, _, _ => exact CF_ok3_1
  | 3, 2, _, _, _ => exact CF_ok3_2
  | 3, 3, _, _, _ => exact CF_ok3_3
  | 3, b + 4, _, _, h => omega
  | 4, 0, _, _, _ => exact CF_ok4_0
  | 4, 1, _, _, _ => exact CF_ok4_1
  | 4, 2, _, _, _ => exact CF_ok4_2
  | 4, 3, _, _, _ => exact CF_ok4_3
  | 4, 4, _, _, _ => exact CF_ok4_4
  | 4, b + 5, _, _, h => omega
  | 5, 0, _, _, _ => exact CF_ok5_0
  | 5, 1, _, _, _ => exact CF_ok5_1
  | 5, 2, _, _, _ => exact CF_ok5_2
  | 5, 3, _, _, _ => exact CF_ok5_3
  | 5, 4, _, _, _ => exact CF_ok5_4
  | 5, 5, _, _, _ => exact CF_ok5_5
  | 5, b + 6, _, _, h => omega
  | 6, 0, _, _, _ => exact CF_ok6_0
  | 6, 1, _, _, _ => exact CF_ok6_1
  | 6, 2, _, _, _ => exact CF_ok6_2
  | 6, 3, _, _, _ => exact CF_ok6_3
  | 6, 4, _, _, _ => exact CF_ok6_4
  | 6, 5, _, _, _ => exact CF_ok6_5
  | 6, 6, _, _, _ => exact CF_ok6_6
  | 6, b + 7, _, _, h => omega
  | 7, 0, _, _, _ => exact CF_ok7_0
  | 7, 1, _, _, _ => exact CF_ok7_1
  | 7, 2, _, _, _ => exact CF_ok7_2
  | 7, 3, _, _, _ => exact CF_ok7_3
  | 7, 4, _, _, _ => exact CF_ok7_4
  | 7, 5, _, _, _ => exact CF_ok7_5
  | 7, 6, _, _, _ => exact CF_ok7_6
  | 7, 7, _, _, _ => exact CF_ok7_7
  | 7, b + 8, _, _, h => omega
  | 8, 0, _, _, _ => exact CF_ok8_0
  | 8, 1, _, _, _ => exact CF_ok8_1
  | 8, 2, _, _, _ => exact CF_ok8_2
  | 8, 3, _, _, _ => exact CF_ok8_3
  | 8, 4, _, _, _ => exact CF_ok8_4
  | 8, 5, _, _, _ => exact CF_ok8_5
  | 8, 6, _, _, _ => exact CF_ok8_6
  | 8, 7, _, _, _ => exact CF_ok8_7
  | 8, 8, _, _, _ => exact CF_ok8_8
  | 9, 0, _, _, _ => exact CF_ok9_0
  | 9, 1, _, _, _ => exact CF_ok9_1
  | 9, 2, _, _, _ => exact CF_ok9_2
  | 9, 3, _, _, _ => exact CF_ok9_3
  | 9, 4, _, _, _ => exact CF_ok9_4
  | 9, 5, _, _, _ => exact CF_ok9_5
  | 9, 6, _, _, _ => exact CF_ok9_6
  | 9, 7, _, _, _ => exact CF_ok9_7
  | 9, 8, _, _, _ => exact CF_ok9_8
  | 10, 0, _, _, _ => exact CF_ok10_0
  | 10, 1, _, _, _ => exact CF_ok10_1
  | 10, 2, _, _, _ => exact CF_ok10_2
  | 10, 3, _, _, _ => exact CF_ok10_3
  | 10, 4, _, _, _ => exact CF_ok10_4
  | 10, 5, _, _, _ => exact CF_ok10_5
  | 10, 6, _, _, _ => exact CF_ok10_6
  | 10, 7, _, _, _ => exact CF_ok10_7
  | 10, 8, _, _, _ => exact CF_ok10_8
  | 11, 0, _, _, _ => exact CF_ok11_0
  | 11, 1, _, _, _ => exact CF_ok11_1
  | 11, 2, _, _, _ => exact CF_ok11_2
  | 11, 3, _, _, _ => exact CF_ok11_3
  | 11, 4, _, _, _ => exact CF_ok11_4
  | 11, 5, _, _, _ => exact CF_ok11_5
  | 11, 6, _, _, _ => exact CF_ok11_6
  | 11, 7, _, _, _ => exact CF_ok11_7
  | 11, 8, _, _, _ => exact CF_ok11_8
  | 12, 0, _, _, _ => exact CF_ok12_0
  | 12, 1, _, _, _ => exact CF_ok12_1
  | 12, 2, _, _, _ => exact CF_ok12_2
  | 12, 3, _, _, _ => exact CF_ok12_3
  | 12, 4, _, _, _ => exact CF_ok12_4
  | 12, 5, _, _, _ => exact CF_ok12_5
  | 12, 6, _, _, _ => exact CF_ok12_6
  | 12, 7, _, _, _ => exact CF_ok12_7
  | 12, 8, _, _, _ => exact CF_ok12_8
  | 13, 0, _, _, _ => exact CF_ok13_0
  | 13, 1, _, _, _ => exact CF_ok13_1
  | 13, 2, _, _, _ => exact CF_ok13_2
  | 13, 3, _, _, _ => exact CF_ok13_3
  | 13, 4, _, _, _ => exact CF_ok13_4
  | 13, 5, _, _, _ => exact CF_ok13_5
  | 13, 6, _, _, _ => exact CF_ok13_6
  | 13, 7, _, _, _ => exact CF_ok13_7
  | 13, 8, _, _, _ => exact CF_ok13_8
  | 14, 0, _, _, _ => exact CF_ok14_0
  | 14, 1, _, _, _ => exact CF_ok14_1
  | 14, 2, _, _, _ => exact CF_ok14_2
  | 14, 3, _, _, _ => exact CF_ok14_3
  | 14, 4, _, _, _ => exact CF_ok14_4
  | 14, 5, _, _, _ => exact CF_ok14_5
  | 14, 6, _, _, _ => exact CF_ok14_6
  | 14, 7, _, _, _ => exact CF_ok14_7
  | 14, 8, _, _, _ => exact CF_ok14_8
  | 15, 0, _, _, _ => exact CF_ok15_0
  | 15, 1, _, _, _ => exact CF_ok15_1
  | 15, 2, _, _, _ => exact CF_ok15_2
  | 15, 3, _, _, _ => exact CF_ok15_3
  | 15, 4, _, _, _ => exact CF_ok15_4
  | 15, 5, _, _, _ => exact CF_ok15_5
  | 15, 6, _, _, _ => exact CF_ok15_6
  | 15, 7, _, _, _ => exact CF_ok15_7
  | 15, 8, _, _, _ => exact CF_ok15_8
  | 16, 0, _, _, _ => exact CF_ok16_0
  | 16, 1, _, _, _ => exact CF_ok16_1
  | 16, 2, _, _, _ => exact CF_ok16_2
  | 16, 3, _, _, _ => exact CF_ok16_3
  | 16, 4, _, _, _ => exact CF_ok16_4
  | 16, 5, _, _, _ => exact CF_ok16_5
  | 16, 6, _, _, _ => exact CF_ok16_6
  | 16, 7, _, _, _ => exact CF_ok16_7
  | 16, 8, _, _, _ => exact CF_ok16_8
  | u + 17, _, h, _, _ => omega
  | _, b + 9, _, h, _ => omega

end Chess.R5.T.Ex
