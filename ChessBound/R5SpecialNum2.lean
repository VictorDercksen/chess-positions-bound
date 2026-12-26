import ChessBound.R5SpecialNum1
/-!
# En passant passes after a move by black, king on ranks 1 to 4 (kernel evaluation)

The modules `R5SpecialNum0` to `R5SpecialNum3` form an import chain, so that they are built one after
the other.
-/

namespace Chess.Count

set_option maxRecDepth 1000000
set_option Elab.async false

theorem ep0a_black : epOK .black 0 [0] (ccOf ccT .black)
    248737196879666368013325577979159850020938541724336128 = true := by
  decide +kernel

theorem ep0b_black : epOK .black 0 [1] (ccOf ccT .black)
    191506806071674337112751451578152823789288799021826048 = true := by
  decide +kernel

theorem ep0c_black : epOK .black 0 [2] (ccOf ccT .black)
    183479228863980756343356417065392651636854975479676928 = true := by
  decide +kernel

theorem ep0d_black : epOK .black 0 [3] (ccOf ccT .black)
    183507591208308077302102903744738647837989218318024704 = true := by
  decide +kernel

theorem ep1a_black : epOK .black 1 [0] (ccOf ccT .black)
    175106414758779378982687959384806022059279109842796544 = true := by
  decide +kernel

theorem ep1b_black : epOK .black 1 [1] (ccOf ccT .black)
    120428184418002185542283612171662763668919150842511360 = true := by
  decide +kernel

theorem ep1c_black : epOK .black 1 [2] (ccOf ccT .black)
    109996432289239604079713909104406997217994880906191104 = true := by
  decide +kernel

theorem ep1d_black : epOK .black 1 [3] (ccOf ccT .black)
    110013455798016695103929082419656836724513970619072128 = true := by
  decide +kernel

theorem ep2a_black : epOK .black 2 [0] (ccOf ccT .black)
    155250218770119865869073603417258882642556698338263040 = true := by
  decide +kernel

theorem ep2b_black : epOK .black 2 [1] (ccOf ccT .black)
    98277186979377644679818664110187483832531190637391552 = true := by
  decide +kernel

theorem ep2c_black : epOK .black 2 [2] (ccOf ccT .black)
    90327061120672063258397718409625872429951624648605769 = true := by
  decide +kernel

theorem ep2d_black : epOK .black 2 [3] (ccOf ccT .black)
    90354217858764523269364633155242980856816769906107824 = true := by
  decide +kernel

theorem ep3a_black : epOK .black 3 [0] (ccOf ccT .black)
    161874057362814589294500049839445099885824864746995712 = true := by
  decide +kernel

theorem ep3b_black : epOK .black 3 [1] (ccOf ccT .black)
    106350030894421191850714467310893614851935442305111552 = true := by
  decide +kernel

theorem ep3c_black : epOK .black 3 [2] (ccOf ccT .black)
    99473964333233473916106350707890893208500320693340752 = true := by
  decide +kernel

theorem ep3d_black : epOK .black 3 [3] (ccOf ccT .black)
    100040167823119878494287212747121589166541470205145044 = true := by
  decide +kernel

end Chess.Count
