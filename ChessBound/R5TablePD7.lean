import ChessBound.R5TablePD6
/-! # The table `PDt` meets its specification (generated list of kernel checks) -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem pd14_0 : [0,1,2,3,4,5].all (chkPD PDt 14) = true := by decide +kernel
theorem pd14_1 : [6,7].all (chkPD PDt 14) = true := by decide +kernel
theorem pd14_2 : [8].all (chkPD PDt 14) = true := by decide +kernel
theorem pd14_3 : [9].all (chkPD PDt 14) = true := by decide +kernel
theorem pd14_4 : [10].all (chkPD PDt 14) = true := by decide +kernel
theorem pd14_5 : [11].all (chkPD PDt 14) = true := by decide +kernel
theorem pd14_6 : [12].all (chkPD PDt 14) = true := by decide +kernel
theorem pd14_7 : [13].all (chkPD PDt 14) = true := by decide +kernel
theorem pd14_8 : [14].all (chkPD PDt 14) = true := by decide +kernel
theorem pd14_9 : [15,16].all (chkPD PDt 14) = true := by decide +kernel
theorem pd15_0 : [0,1,2,3,4,5].all (chkPD PDt 15) = true := by decide +kernel
theorem pd15_1 : [6,7].all (chkPD PDt 15) = true := by decide +kernel
theorem pd15_2 : [8].all (chkPD PDt 15) = true := by decide +kernel
theorem pd15_3 : [9].all (chkPD PDt 15) = true := by decide +kernel
theorem pd15_4 : [10].all (chkPD PDt 15) = true := by decide +kernel
theorem pd15_5 : [11].all (chkPD PDt 15) = true := by decide +kernel
theorem pd15_6 : [12].all (chkPD PDt 15) = true := by decide +kernel
theorem pd15_7 : [13].all (chkPD PDt 15) = true := by decide +kernel
theorem pd15_8 : [14].all (chkPD PDt 15) = true := by decide +kernel
theorem pd15_9 : [15,16].all (chkPD PDt 15) = true := by decide +kernel

end Chess.R5.T
