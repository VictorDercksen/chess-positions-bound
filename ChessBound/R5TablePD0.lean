import ChessBound.R5TableGen
/-! # The table `PDt` meets its specification (generated list of kernel checks) -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cm_ok : chkCm = true := by decide +kernel
theorem pd0 : chkPD0 PDt = true := by decide +kernel
theorem pd0_0 : [0,1,2,3,4,5].all (chkPD PDt 0) = true := by decide +kernel
theorem pd0_1 : [6,7].all (chkPD PDt 0) = true := by decide +kernel
theorem pd0_2 : [8].all (chkPD PDt 0) = true := by decide +kernel
theorem pd0_3 : [9].all (chkPD PDt 0) = true := by decide +kernel
theorem pd0_4 : [10].all (chkPD PDt 0) = true := by decide +kernel
theorem pd0_5 : [11].all (chkPD PDt 0) = true := by decide +kernel
theorem pd0_6 : [12].all (chkPD PDt 0) = true := by decide +kernel
theorem pd0_7 : [13].all (chkPD PDt 0) = true := by decide +kernel
theorem pd0_8 : [14].all (chkPD PDt 0) = true := by decide +kernel
theorem pd0_9 : [15,16].all (chkPD PDt 0) = true := by decide +kernel
theorem pd1_0 : [0,1,2,3,4,5].all (chkPD PDt 1) = true := by decide +kernel
theorem pd1_1 : [6,7].all (chkPD PDt 1) = true := by decide +kernel
theorem pd1_2 : [8].all (chkPD PDt 1) = true := by decide +kernel
theorem pd1_3 : [9].all (chkPD PDt 1) = true := by decide +kernel
theorem pd1_4 : [10].all (chkPD PDt 1) = true := by decide +kernel
theorem pd1_5 : [11].all (chkPD PDt 1) = true := by decide +kernel
theorem pd1_6 : [12].all (chkPD PDt 1) = true := by decide +kernel
theorem pd1_7 : [13].all (chkPD PDt 1) = true := by decide +kernel
theorem pd1_8 : [14].all (chkPD PDt 1) = true := by decide +kernel
theorem pd1_9 : [15,16].all (chkPD PDt 1) = true := by decide +kernel

end Chess.R5.T
