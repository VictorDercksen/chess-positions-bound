import ChessBound.R5TablePD5
/-! # The table `PDt` meets its specification (generated list of kernel checks) -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem pd12_0 : [0,1,2,3,4,5].all (chkPD PDt 12) = true := by decide +kernel
theorem pd12_1 : [6,7].all (chkPD PDt 12) = true := by decide +kernel
theorem pd12_2 : [8].all (chkPD PDt 12) = true := by decide +kernel
theorem pd12_3 : [9].all (chkPD PDt 12) = true := by decide +kernel
theorem pd12_4 : [10].all (chkPD PDt 12) = true := by decide +kernel
theorem pd12_5 : [11].all (chkPD PDt 12) = true := by decide +kernel
theorem pd12_6 : [12].all (chkPD PDt 12) = true := by decide +kernel
theorem pd12_7 : [13].all (chkPD PDt 12) = true := by decide +kernel
theorem pd12_8 : [14].all (chkPD PDt 12) = true := by decide +kernel
theorem pd12_9 : [15,16].all (chkPD PDt 12) = true := by decide +kernel
theorem pd13_0 : [0,1,2,3,4,5].all (chkPD PDt 13) = true := by decide +kernel
theorem pd13_1 : [6,7].all (chkPD PDt 13) = true := by decide +kernel
theorem pd13_2 : [8].all (chkPD PDt 13) = true := by decide +kernel
theorem pd13_3 : [9].all (chkPD PDt 13) = true := by decide +kernel
theorem pd13_4 : [10].all (chkPD PDt 13) = true := by decide +kernel
theorem pd13_5 : [11].all (chkPD PDt 13) = true := by decide +kernel
theorem pd13_6 : [12].all (chkPD PDt 13) = true := by decide +kernel
theorem pd13_7 : [13].all (chkPD PDt 13) = true := by decide +kernel
theorem pd13_8 : [14].all (chkPD PDt 13) = true := by decide +kernel
theorem pd13_9 : [15,16].all (chkPD PDt 13) = true := by decide +kernel

end Chess.R5.T
