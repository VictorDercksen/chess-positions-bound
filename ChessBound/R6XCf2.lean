import ChessBound.R6ExPv
/-!
# Exact constants: the coefficients `CF` with their check (all tables use them)
-/

namespace Chess.R5.T.Ex
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option Elab.async false

mkCF 12
mkCF 13
mkCF 14
mkCF 15
mkCF 16

theorem CF_ok12_0 : chkCF1 CF12 12 0 = true := by decide +kernel
theorem CF_ok12_1 : chkCF1 CF12 12 1 = true := by decide +kernel
theorem CF_ok12_2 : chkCF1 CF12 12 2 = true := by decide +kernel
theorem CF_ok12_3 : chkCF1 CF12 12 3 = true := by decide +kernel
theorem CF_ok12_4 : chkCF1 CF12 12 4 = true := by decide +kernel
theorem CF_ok12_5 : chkCF1 CF12 12 5 = true := by decide +kernel
theorem CF_ok12_6 : chkCF1 CF12 12 6 = true := by decide +kernel
theorem CF_ok12_7 : chkCF1 CF12 12 7 = true := by decide +kernel
theorem CF_ok12_8 : chkCF1 CF12 12 8 = true := by decide +kernel
theorem CF_ok13_0 : chkCF1 CF13 13 0 = true := by decide +kernel
theorem CF_ok13_1 : chkCF1 CF13 13 1 = true := by decide +kernel
theorem CF_ok13_2 : chkCF1 CF13 13 2 = true := by decide +kernel
theorem CF_ok13_3 : chkCF1 CF13 13 3 = true := by decide +kernel
theorem CF_ok13_4 : chkCF1 CF13 13 4 = true := by decide +kernel
theorem CF_ok13_5 : chkCF1 CF13 13 5 = true := by decide +kernel
theorem CF_ok13_6 : chkCF1 CF13 13 6 = true := by decide +kernel
theorem CF_ok13_7 : chkCF1 CF13 13 7 = true := by decide +kernel
theorem CF_ok13_8 : chkCF1 CF13 13 8 = true := by decide +kernel
theorem CF_ok14_0 : chkCF1 CF14 14 0 = true := by decide +kernel
theorem CF_ok14_1 : chkCF1 CF14 14 1 = true := by decide +kernel
theorem CF_ok14_2 : chkCF1 CF14 14 2 = true := by decide +kernel
theorem CF_ok14_3 : chkCF1 CF14 14 3 = true := by decide +kernel
theorem CF_ok14_4 : chkCF1 CF14 14 4 = true := by decide +kernel
theorem CF_ok14_5 : chkCF1 CF14 14 5 = true := by decide +kernel
theorem CF_ok14_6 : chkCF1 CF14 14 6 = true := by decide +kernel
theorem CF_ok14_7 : chkCF1 CF14 14 7 = true := by decide +kernel
theorem CF_ok14_8 : chkCF1 CF14 14 8 = true := by decide +kernel
theorem CF_ok15_0 : chkCF1 CF15 15 0 = true := by decide +kernel
theorem CF_ok15_1 : chkCF1 CF15 15 1 = true := by decide +kernel
theorem CF_ok15_2 : chkCF1 CF15 15 2 = true := by decide +kernel
theorem CF_ok15_3 : chkCF1 CF15 15 3 = true := by decide +kernel
theorem CF_ok15_4 : chkCF1 CF15 15 4 = true := by decide +kernel
theorem CF_ok15_5 : chkCF1 CF15 15 5 = true := by decide +kernel
theorem CF_ok15_6 : chkCF1 CF15 15 6 = true := by decide +kernel
theorem CF_ok15_7 : chkCF1 CF15 15 7 = true := by decide +kernel
theorem CF_ok15_8 : chkCF1 CF15 15 8 = true := by decide +kernel
theorem CF_ok16_0 : chkCF1 CF16 16 0 = true := by decide +kernel
theorem CF_ok16_1 : chkCF1 CF16 16 1 = true := by decide +kernel
theorem CF_ok16_2 : chkCF1 CF16 16 2 = true := by decide +kernel
theorem CF_ok16_3 : chkCF1 CF16 16 3 = true := by decide +kernel
theorem CF_ok16_4 : chkCF1 CF16 16 4 = true := by decide +kernel
theorem CF_ok16_5 : chkCF1 CF16 16 5 = true := by decide +kernel
theorem CF_ok16_6 : chkCF1 CF16 16 6 = true := by decide +kernel
theorem CF_ok16_7 : chkCF1 CF16 16 7 = true := by decide +kernel
theorem CF_ok16_8 : chkCF1 CF16 16 8 = true := by decide +kernel

end Chess.R5.T.Ex
