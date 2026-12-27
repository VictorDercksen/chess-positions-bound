import ChessBound.R5TablePD3
/-! # The table `PDt` meets its specification (generated list of kernel checks) -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem pd8_0 : [0,1,2,3,4,5].all (chkPD PDt 8) = true := by decide +kernel
theorem pd8_1 : [6,7].all (chkPD PDt 8) = true := by decide +kernel
theorem pd8_2 : [8].all (chkPD PDt 8) = true := by decide +kernel
theorem pd8_3 : [9].all (chkPD PDt 8) = true := by decide +kernel
theorem pd8_4 : [10].all (chkPD PDt 8) = true := by decide +kernel
theorem pd8_5 : [11].all (chkPD PDt 8) = true := by decide +kernel
theorem pd8_6 : [12].all (chkPD PDt 8) = true := by decide +kernel
theorem pd8_7 : [13].all (chkPD PDt 8) = true := by decide +kernel
theorem pd8_8 : [14].all (chkPD PDt 8) = true := by decide +kernel
theorem pd8_9 : [15,16].all (chkPD PDt 8) = true := by decide +kernel
theorem pd9_0 : [0,1,2,3,4,5].all (chkPD PDt 9) = true := by decide +kernel
theorem pd9_1 : [6,7].all (chkPD PDt 9) = true := by decide +kernel
theorem pd9_2 : [8].all (chkPD PDt 9) = true := by decide +kernel
theorem pd9_3 : [9].all (chkPD PDt 9) = true := by decide +kernel
theorem pd9_4 : [10].all (chkPD PDt 9) = true := by decide +kernel
theorem pd9_5 : [11].all (chkPD PDt 9) = true := by decide +kernel
theorem pd9_6 : [12].all (chkPD PDt 9) = true := by decide +kernel
theorem pd9_7 : [13].all (chkPD PDt 9) = true := by decide +kernel
theorem pd9_8 : [14].all (chkPD PDt 9) = true := by decide +kernel
theorem pd9_9 : [15,16].all (chkPD PDt 9) = true := by decide +kernel

end Chess.R5.T
