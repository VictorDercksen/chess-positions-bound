import ChessBound.R6ExPv
/-!
# Exact constants: the coefficients `CF` with their check (all tables use them)
-/

namespace Chess.R5.T.Ex
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option Elab.async false

mkCF 9
mkCF 10
mkCF 11

theorem CF_ok9_0 : chkCF1 CF9 9 0 = true := by decide +kernel
theorem CF_ok9_1 : chkCF1 CF9 9 1 = true := by decide +kernel
theorem CF_ok9_2 : chkCF1 CF9 9 2 = true := by decide +kernel
theorem CF_ok9_3 : chkCF1 CF9 9 3 = true := by decide +kernel
theorem CF_ok9_4 : chkCF1 CF9 9 4 = true := by decide +kernel
theorem CF_ok9_5 : chkCF1 CF9 9 5 = true := by decide +kernel
theorem CF_ok9_6 : chkCF1 CF9 9 6 = true := by decide +kernel
theorem CF_ok9_7 : chkCF1 CF9 9 7 = true := by decide +kernel
theorem CF_ok9_8 : chkCF1 CF9 9 8 = true := by decide +kernel
theorem CF_ok10_0 : chkCF1 CF10 10 0 = true := by decide +kernel
theorem CF_ok10_1 : chkCF1 CF10 10 1 = true := by decide +kernel
theorem CF_ok10_2 : chkCF1 CF10 10 2 = true := by decide +kernel
theorem CF_ok10_3 : chkCF1 CF10 10 3 = true := by decide +kernel
theorem CF_ok10_4 : chkCF1 CF10 10 4 = true := by decide +kernel
theorem CF_ok10_5 : chkCF1 CF10 10 5 = true := by decide +kernel
theorem CF_ok10_6 : chkCF1 CF10 10 6 = true := by decide +kernel
theorem CF_ok10_7 : chkCF1 CF10 10 7 = true := by decide +kernel
theorem CF_ok10_8 : chkCF1 CF10 10 8 = true := by decide +kernel
theorem CF_ok11_0 : chkCF1 CF11 11 0 = true := by decide +kernel
theorem CF_ok11_1 : chkCF1 CF11 11 1 = true := by decide +kernel
theorem CF_ok11_2 : chkCF1 CF11 11 2 = true := by decide +kernel
theorem CF_ok11_3 : chkCF1 CF11 11 3 = true := by decide +kernel
theorem CF_ok11_4 : chkCF1 CF11 11 4 = true := by decide +kernel
theorem CF_ok11_5 : chkCF1 CF11 11 5 = true := by decide +kernel
theorem CF_ok11_6 : chkCF1 CF11 11 6 = true := by decide +kernel
theorem CF_ok11_7 : chkCF1 CF11 11 7 = true := by decide +kernel
theorem CF_ok11_8 : chkCF1 CF11 11 8 = true := by decide +kernel

end Chess.R5.T.Ex
