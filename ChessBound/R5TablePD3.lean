import ChessBound.R5TablePD2
/-! # The table `PDt` meets its specification (generated list of kernel checks) -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem pd6_0 : [0,1,2,3,4,5].all (chkPD PDt 6) = true := by decide +kernel
theorem pd6_1 : [6,7].all (chkPD PDt 6) = true := by decide +kernel
theorem pd6_2 : [8].all (chkPD PDt 6) = true := by decide +kernel
theorem pd6_3 : [9].all (chkPD PDt 6) = true := by decide +kernel
theorem pd6_4 : [10].all (chkPD PDt 6) = true := by decide +kernel
theorem pd6_5 : [11].all (chkPD PDt 6) = true := by decide +kernel
theorem pd6_6 : [12].all (chkPD PDt 6) = true := by decide +kernel
theorem pd6_7 : [13].all (chkPD PDt 6) = true := by decide +kernel
theorem pd6_8 : [14].all (chkPD PDt 6) = true := by decide +kernel
theorem pd6_9 : [15,16].all (chkPD PDt 6) = true := by decide +kernel
theorem pd7_0 : [0,1,2,3,4,5].all (chkPD PDt 7) = true := by decide +kernel
theorem pd7_1 : [6,7].all (chkPD PDt 7) = true := by decide +kernel
theorem pd7_2 : [8].all (chkPD PDt 7) = true := by decide +kernel
theorem pd7_3 : [9].all (chkPD PDt 7) = true := by decide +kernel
theorem pd7_4 : [10].all (chkPD PDt 7) = true := by decide +kernel
theorem pd7_5 : [11].all (chkPD PDt 7) = true := by decide +kernel
theorem pd7_6 : [12].all (chkPD PDt 7) = true := by decide +kernel
theorem pd7_7 : [13].all (chkPD PDt 7) = true := by decide +kernel
theorem pd7_8 : [14].all (chkPD PDt 7) = true := by decide +kernel
theorem pd7_9 : [15,16].all (chkPD PDt 7) = true := by decide +kernel

end Chess.R5.T
