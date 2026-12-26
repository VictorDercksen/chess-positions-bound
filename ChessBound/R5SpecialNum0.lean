import ChessBound.R5SpecialSum
/-!
# En passant passes after a move by white, king on ranks 1 to 4 (kernel evaluation)

The modules `R5SpecialNum0` to `R5SpecialNum3` form an import chain, so that they are built one after
the other.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem ep0a_white : epOK .white 0 [0] (ccOf ccT .white)
    253024465326027360551690104097806502360960532089929728 = true := by
  decide +kernel

theorem ep0b_white : epOK .white 0 [1] (ccOf ccT .white)
    193689632204420563058076946824359103667338216078311424 = true := by
  decide +kernel

theorem ep0c_white : epOK .white 0 [2] (ccOf ccT .white)
    188664232735593401544291076444624547088173725343547392 = true := by
  decide +kernel

theorem ep0d_white : epOK .white 0 [3] (ccOf ccT .white)
    189228703880124008294738890259004801245929468885204992 = true := by
  decide +kernel

theorem ep1a_white : epOK .white 1 [0] (ccOf ccT .white)
    165952664943330772091239848919640774706317257225535488 = true := by
  decide +kernel

theorem ep1b_white : epOK .white 1 [1] (ccOf ccT .white)
    104387399134369193400859727475715432342198983283552256 = true := by
  decide +kernel

theorem ep1c_white : epOK .white 1 [2] (ccOf ccT .white)
    98623198088814055032820497812524256500249335358762560 = true := by
  decide +kernel

theorem ep1d_white : epOK .white 1 [3] (ccOf ccT .white)
    98961646843336761693922824031632589548553432792534912 = true := by
  decide +kernel

theorem ep2a_white : epOK .white 2 [0] (ccOf ccT .white)
    146411610185864522555542632885230886163801522143494144 = true := by
  decide +kernel

theorem ep2b_white : epOK .white 2 [1] (ccOf ccT .white)
    90253633335276588352142168887387868286242160315083776 = true := by
  decide +kernel

theorem ep2c_white : epOK .white 2 [2] (ccOf ccT .white)
    79702692243930964744582785533506956813740292262231316 = true := by
  decide +kernel

theorem ep2d_white : epOK .white 2 [3] (ccOf ccT .white)
    80583275234161180487620098821457481569551063481650086 = true := by
  decide +kernel

theorem ep3a_white : epOK .white 3 [0] (ccOf ccT .white)
    133464002617218263260616928585036700833746823347175424 = true := by
  decide +kernel

theorem ep3b_white : epOK .white 3 [1] (ccOf ccT .white)
    70360268224676479549018099671133256836258683989478144 = true := by
  decide +kernel

theorem ep3c_white : epOK .white 3 [2] (ccOf ccT .white)
    67016146987553219044984658122354256651916344621055279 = true := by
  decide +kernel

theorem ep3d_white : epOK .white 3 [3] (ccOf ccT .white)
    67324968228199002188999163050819369365549520063777266 = true := by
  decide +kernel

end Chess.Count
