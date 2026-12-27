import ChessBound.R5TablePD1
/-! # The table `PDt` meets its specification (generated list of kernel checks) -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem pd4_0 : [0,1,2,3,4,5].all (chkPD PDt 4) = true := by decide +kernel
theorem pd4_1 : [6,7].all (chkPD PDt 4) = true := by decide +kernel
theorem pd4_2 : [8].all (chkPD PDt 4) = true := by decide +kernel
theorem pd4_3 : [9].all (chkPD PDt 4) = true := by decide +kernel
theorem pd4_4 : [10].all (chkPD PDt 4) = true := by decide +kernel
theorem pd4_5 : [11].all (chkPD PDt 4) = true := by decide +kernel
theorem pd4_6 : [12].all (chkPD PDt 4) = true := by decide +kernel
theorem pd4_7 : [13].all (chkPD PDt 4) = true := by decide +kernel
theorem pd4_8 : [14].all (chkPD PDt 4) = true := by decide +kernel
theorem pd4_9 : [15,16].all (chkPD PDt 4) = true := by decide +kernel
theorem pd5_0 : [0,1,2,3,4,5].all (chkPD PDt 5) = true := by decide +kernel
theorem pd5_1 : [6,7].all (chkPD PDt 5) = true := by decide +kernel
theorem pd5_2 : [8].all (chkPD PDt 5) = true := by decide +kernel
theorem pd5_3 : [9].all (chkPD PDt 5) = true := by decide +kernel
theorem pd5_4 : [10].all (chkPD PDt 5) = true := by decide +kernel
theorem pd5_5 : [11].all (chkPD PDt 5) = true := by decide +kernel
theorem pd5_6 : [12].all (chkPD PDt 5) = true := by decide +kernel
theorem pd5_7 : [13].all (chkPD PDt 5) = true := by decide +kernel
theorem pd5_8 : [14].all (chkPD PDt 5) = true := by decide +kernel
theorem pd5_9 : [15,16].all (chkPD PDt 5) = true := by decide +kernel

end Chess.R5.T
