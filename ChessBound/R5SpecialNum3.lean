import ChessBound.R5SpecialNum2
/-!
# En passant passes after a move by black, king on ranks 5 to 8 (kernel evaluation)

The modules `R5SpecialNum0` to `R5SpecialNum3` form an import chain, so that they are built one after
the other.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem ep4a_black : epOK .black 4 [0] (ccOf ccT .black)
    133464002617218263260616928585036700833746823347175424 = true := by
  decide +kernel

theorem ep4b_black : epOK .black 4 [1] (ccOf ccT .black)
    70360268224676479549018099671133256836258683989478144 = true := by
  decide +kernel

theorem ep4c_black : epOK .black 4 [2] (ccOf ccT .black)
    67016146987553219044984658122354256651916344621055279 = true := by
  decide +kernel

theorem ep4d_black : epOK .black 4 [3] (ccOf ccT .black)
    67324968228199002188999163050819369365549520063777266 = true := by
  decide +kernel

theorem ep5a_black : epOK .black 5 [0] (ccOf ccT .black)
    146411610185864522555542632885230886163801522143494144 = true := by
  decide +kernel

theorem ep5b_black : epOK .black 5 [1] (ccOf ccT .black)
    90253633335276588352142168887387868286242160315083776 = true := by
  decide +kernel

theorem ep5c_black : epOK .black 5 [2] (ccOf ccT .black)
    79702692243930964744582785533506956813740292262231316 = true := by
  decide +kernel

theorem ep5d_black : epOK .black 5 [3] (ccOf ccT .black)
    80583275234161180487620098821457481569551063481650086 = true := by
  decide +kernel

theorem ep6a_black : epOK .black 6 [0] (ccOf ccT .black)
    165952664943330772091239848919640774706317257225535488 = true := by
  decide +kernel

theorem ep6b_black : epOK .black 6 [1] (ccOf ccT .black)
    104387399134369193400859727475715432342198983283552256 = true := by
  decide +kernel

theorem ep6c_black : epOK .black 6 [2] (ccOf ccT .black)
    98623198088814055032820497812524256500249335358762560 = true := by
  decide +kernel

theorem ep6d_black : epOK .black 6 [3] (ccOf ccT .black)
    98961646843336761693922824031632589548553432792534912 = true := by
  decide +kernel

theorem ep7a_black : epOK .black 7 [0] (ccOf ccT .black)
    253024465326027360551690104097806502360960532089929728 = true := by
  decide +kernel

theorem ep7b_black : epOK .black 7 [1] (ccOf ccT .black)
    193689632204420563058076946824359103667338216078311424 = true := by
  decide +kernel

theorem ep7c_black : epOK .black 7 [2] (ccOf ccT .black)
    188664232735593401544291076444624547088173725343547392 = true := by
  decide +kernel

theorem ep7d_black : epOK .black 7 [3] (ccOf ccT .black)
    189228703880124008294738890259004801245929468885204992 = true := by
  decide +kernel

end Chess.Count
