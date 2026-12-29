import ChessBound.R6ExPv
/-!
# Exact constants: the coefficients `CF` with their check (all tables use them)
-/

namespace Chess.R5.T.Ex
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option Elab.async false

mkCF 0
mkCF 1
mkCF 2
mkCF 3
mkCF 4
mkCF 5
mkCF 6
mkCF 7
mkCF 8

theorem CF_ok0_0 : chkCF1 CF0 0 0 = true := by decide +kernel
theorem CF_ok1_0 : chkCF1 CF1 1 0 = true := by decide +kernel
theorem CF_ok1_1 : chkCF1 CF1 1 1 = true := by decide +kernel
theorem CF_ok2_0 : chkCF1 CF2 2 0 = true := by decide +kernel
theorem CF_ok2_1 : chkCF1 CF2 2 1 = true := by decide +kernel
theorem CF_ok2_2 : chkCF1 CF2 2 2 = true := by decide +kernel
theorem CF_ok3_0 : chkCF1 CF3 3 0 = true := by decide +kernel
theorem CF_ok3_1 : chkCF1 CF3 3 1 = true := by decide +kernel
theorem CF_ok3_2 : chkCF1 CF3 3 2 = true := by decide +kernel
theorem CF_ok3_3 : chkCF1 CF3 3 3 = true := by decide +kernel
theorem CF_ok4_0 : chkCF1 CF4 4 0 = true := by decide +kernel
theorem CF_ok4_1 : chkCF1 CF4 4 1 = true := by decide +kernel
theorem CF_ok4_2 : chkCF1 CF4 4 2 = true := by decide +kernel
theorem CF_ok4_3 : chkCF1 CF4 4 3 = true := by decide +kernel
theorem CF_ok4_4 : chkCF1 CF4 4 4 = true := by decide +kernel
theorem CF_ok5_0 : chkCF1 CF5 5 0 = true := by decide +kernel
theorem CF_ok5_1 : chkCF1 CF5 5 1 = true := by decide +kernel
theorem CF_ok5_2 : chkCF1 CF5 5 2 = true := by decide +kernel
theorem CF_ok5_3 : chkCF1 CF5 5 3 = true := by decide +kernel
theorem CF_ok5_4 : chkCF1 CF5 5 4 = true := by decide +kernel
theorem CF_ok5_5 : chkCF1 CF5 5 5 = true := by decide +kernel
theorem CF_ok6_0 : chkCF1 CF6 6 0 = true := by decide +kernel
theorem CF_ok6_1 : chkCF1 CF6 6 1 = true := by decide +kernel
theorem CF_ok6_2 : chkCF1 CF6 6 2 = true := by decide +kernel
theorem CF_ok6_3 : chkCF1 CF6 6 3 = true := by decide +kernel
theorem CF_ok6_4 : chkCF1 CF6 6 4 = true := by decide +kernel
theorem CF_ok6_5 : chkCF1 CF6 6 5 = true := by decide +kernel
theorem CF_ok6_6 : chkCF1 CF6 6 6 = true := by decide +kernel
theorem CF_ok7_0 : chkCF1 CF7 7 0 = true := by decide +kernel
theorem CF_ok7_1 : chkCF1 CF7 7 1 = true := by decide +kernel
theorem CF_ok7_2 : chkCF1 CF7 7 2 = true := by decide +kernel
theorem CF_ok7_3 : chkCF1 CF7 7 3 = true := by decide +kernel
theorem CF_ok7_4 : chkCF1 CF7 7 4 = true := by decide +kernel
theorem CF_ok7_5 : chkCF1 CF7 7 5 = true := by decide +kernel
theorem CF_ok7_6 : chkCF1 CF7 7 6 = true := by decide +kernel
theorem CF_ok7_7 : chkCF1 CF7 7 7 = true := by decide +kernel
theorem CF_ok8_0 : chkCF1 CF8 8 0 = true := by decide +kernel
theorem CF_ok8_1 : chkCF1 CF8 8 1 = true := by decide +kernel
theorem CF_ok8_2 : chkCF1 CF8 8 2 = true := by decide +kernel
theorem CF_ok8_3 : chkCF1 CF8 8 3 = true := by decide +kernel
theorem CF_ok8_4 : chkCF1 CF8 8 4 = true := by decide +kernel
theorem CF_ok8_5 : chkCF1 CF8 8 5 = true := by decide +kernel
theorem CF_ok8_6 : chkCF1 CF8 8 6 = true := by decide +kernel
theorem CF_ok8_7 : chkCF1 CF8 8 7 = true := by decide +kernel
theorem CF_ok8_8 : chkCF1 CF8 8 8 = true := by decide +kernel

end Chess.R5.T.Ex
