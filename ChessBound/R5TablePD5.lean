import ChessBound.R5TablePD4
/-! # The table `PDt` meets its specification (generated list of kernel checks) -/

namespace Chess.R5.T

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem pd10_0 : [0,1,2,3,4,5].all (chkPD PDt 10) = true := by decide +kernel
theorem pd10_1 : [6,7].all (chkPD PDt 10) = true := by decide +kernel
theorem pd10_2 : [8].all (chkPD PDt 10) = true := by decide +kernel
theorem pd10_3 : [9].all (chkPD PDt 10) = true := by decide +kernel
theorem pd10_4 : [10].all (chkPD PDt 10) = true := by decide +kernel
theorem pd10_5 : [11].all (chkPD PDt 10) = true := by decide +kernel
theorem pd10_6 : [12].all (chkPD PDt 10) = true := by decide +kernel
theorem pd10_7 : [13].all (chkPD PDt 10) = true := by decide +kernel
theorem pd10_8 : [14].all (chkPD PDt 10) = true := by decide +kernel
theorem pd10_9 : [15,16].all (chkPD PDt 10) = true := by decide +kernel
theorem pd11_0 : [0,1,2,3,4,5].all (chkPD PDt 11) = true := by decide +kernel
theorem pd11_1 : [6,7].all (chkPD PDt 11) = true := by decide +kernel
theorem pd11_2 : [8].all (chkPD PDt 11) = true := by decide +kernel
theorem pd11_3 : [9].all (chkPD PDt 11) = true := by decide +kernel
theorem pd11_4 : [10].all (chkPD PDt 11) = true := by decide +kernel
theorem pd11_5 : [11].all (chkPD PDt 11) = true := by decide +kernel
theorem pd11_6 : [12].all (chkPD PDt 11) = true := by decide +kernel
theorem pd11_7 : [13].all (chkPD PDt 11) = true := by decide +kernel
theorem pd11_8 : [14].all (chkPD PDt 11) = true := by decide +kernel
theorem pd11_9 : [15,16].all (chkPD PDt 11) = true := by decide +kernel

end Chess.R5.T
