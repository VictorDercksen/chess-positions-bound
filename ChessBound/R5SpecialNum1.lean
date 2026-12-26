import ChessBound.R5SpecialNum0
/-!
# En passant passes after a move by white, king on ranks 5 to 8 (kernel evaluation)

The modules `R5SpecialNum0` to `R5SpecialNum3` form an import chain, so that they are built one after
the other.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem ep4a_white : epOK .white 4 [0] (ccOf ccT .white)
    161874057362814589294500049839445099885824864746995712 = true := by
  decide +kernel

theorem ep4b_white : epOK .white 4 [1] (ccOf ccT .white)
    106350030894421191850714467310893614851935442305111552 = true := by
  decide +kernel

theorem ep4c_white : epOK .white 4 [2] (ccOf ccT .white)
    99473964333233473916106350707890893208500320693340752 = true := by
  decide +kernel

theorem ep4d_white : epOK .white 4 [3] (ccOf ccT .white)
    100040167823119878494287212747121589166541470205145044 = true := by
  decide +kernel

theorem ep5a_white : epOK .white 5 [0] (ccOf ccT .white)
    155250218770119865869073603417258882642556698338263040 = true := by
  decide +kernel

theorem ep5b_white : epOK .white 5 [1] (ccOf ccT .white)
    98277186979377644679818664110187483832531190637391552 = true := by
  decide +kernel

theorem ep5c_white : epOK .white 5 [2] (ccOf ccT .white)
    90327061120672063258397718409625872429951624648605769 = true := by
  decide +kernel

theorem ep5d_white : epOK .white 5 [3] (ccOf ccT .white)
    90354217858764523269364633155242980856816769906107824 = true := by
  decide +kernel

theorem ep6a_white : epOK .white 6 [0] (ccOf ccT .white)
    175106414758779378982687959384806022059279109842796544 = true := by
  decide +kernel

theorem ep6b_white : epOK .white 6 [1] (ccOf ccT .white)
    120428184418002185542283612171662763668919150842511360 = true := by
  decide +kernel

theorem ep6c_white : epOK .white 6 [2] (ccOf ccT .white)
    109996432289239604079713909104406997217994880906191104 = true := by
  decide +kernel

theorem ep6d_white : epOK .white 6 [3] (ccOf ccT .white)
    110013455798016695103929082419656836724513970619072128 = true := by
  decide +kernel

theorem ep7a_white : epOK .white 7 [0] (ccOf ccT .white)
    248737196879666368013325577979159850020938541724336128 = true := by
  decide +kernel

theorem ep7b_white : epOK .white 7 [1] (ccOf ccT .white)
    191506806071674337112751451578152823789288799021826048 = true := by
  decide +kernel

theorem ep7c_white : epOK .white 7 [2] (ccOf ccT .white)
    183479228863980756343356417065392651636854975479676928 = true := by
  decide +kernel

theorem ep7d_white : epOK .white 7 [3] (ccOf ccT .white)
    183507591208308077302102903744738647837989218318024704 = true := by
  decide +kernel

end Chess.Count
