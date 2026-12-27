import ChessBound.R5TablePD0
/-! # The table `PDt` meets its specification (generated list of kernel checks) -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem pd2_0 : [0,1,2,3,4,5].all (chkPD PDt 2) = true := by decide +kernel
theorem pd2_1 : [6,7].all (chkPD PDt 2) = true := by decide +kernel
theorem pd2_2 : [8].all (chkPD PDt 2) = true := by decide +kernel
theorem pd2_3 : [9].all (chkPD PDt 2) = true := by decide +kernel
theorem pd2_4 : [10].all (chkPD PDt 2) = true := by decide +kernel
theorem pd2_5 : [11].all (chkPD PDt 2) = true := by decide +kernel
theorem pd2_6 : [12].all (chkPD PDt 2) = true := by decide +kernel
theorem pd2_7 : [13].all (chkPD PDt 2) = true := by decide +kernel
theorem pd2_8 : [14].all (chkPD PDt 2) = true := by decide +kernel
theorem pd2_9 : [15,16].all (chkPD PDt 2) = true := by decide +kernel
theorem pd3_0 : [0,1,2,3,4,5].all (chkPD PDt 3) = true := by decide +kernel
theorem pd3_1 : [6,7].all (chkPD PDt 3) = true := by decide +kernel
theorem pd3_2 : [8].all (chkPD PDt 3) = true := by decide +kernel
theorem pd3_3 : [9].all (chkPD PDt 3) = true := by decide +kernel
theorem pd3_4 : [10].all (chkPD PDt 3) = true := by decide +kernel
theorem pd3_5 : [11].all (chkPD PDt 3) = true := by decide +kernel
theorem pd3_6 : [12].all (chkPD PDt 3) = true := by decide +kernel
theorem pd3_7 : [13].all (chkPD PDt 3) = true := by decide +kernel
theorem pd3_8 : [14].all (chkPD PDt 3) = true := by decide +kernel
theorem pd3_9 : [15,16].all (chkPD PDt 3) = true := by decide +kernel

end Chess.R5.T
