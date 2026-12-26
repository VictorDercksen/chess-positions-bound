import ChessBound.R5SpecialRest
import ChessBound.Invariant
/-!
# Positions with a castling right or an en passant target

Bound `33666715424013145530827453382133260889527616` (about 3.37e43) for the positions satisfying `Inv`
that have a castling right or an en passant target, and the resulting bound for all reachable
positions.

| Part | Bound |
|---|---|
| a castling right for one side only, no target | 1.757e43 |
| castling rights for both sides, no target | 1.8e41 |
| en passant target, no castling right | 1.547e43 |
| en passant target and a castling right | 4.5e41 |
-/

namespace Chess.Count

set_option maxRecDepth 100000
set_option Elab.async false

def epValsW : List (Nat × Nat × Nat × Nat) := [
  (253024465326027360551690104097806502360960532089929728,
    193689632204420563058076946824359103667338216078311424,
    188664232735593401544291076444624547088173725343547392,
    189228703880124008294738890259004801245929468885204992),
  (165952664943330772091239848919640774706317257225535488,
    104387399134369193400859727475715432342198983283552256,
    98623198088814055032820497812524256500249335358762560,
    98961646843336761693922824031632589548553432792534912),
  (146411610185864522555542632885230886163801522143494144,
    90253633335276588352142168887387868286242160315083776,
    79702692243930964744582785533506956813740292262231316,
    80583275234161180487620098821457481569551063481650086),
  (133464002617218263260616928585036700833746823347175424,
    70360268224676479549018099671133256836258683989478144,
    67016146987553219044984658122354256651916344621055279,
    67324968228199002188999163050819369365549520063777266),
  (161874057362814589294500049839445099885824864746995712,
    106350030894421191850714467310893614851935442305111552,
    99473964333233473916106350707890893208500320693340752,
    100040167823119878494287212747121589166541470205145044),
  (155250218770119865869073603417258882642556698338263040,
    98277186979377644679818664110187483832531190637391552,
    90327061120672063258397718409625872429951624648605769,
    90354217858764523269364633155242980856816769906107824),
  (175106414758779378982687959384806022059279109842796544,
    120428184418002185542283612171662763668919150842511360,
    109996432289239604079713909104406997217994880906191104,
    110013455798016695103929082419656836724513970619072128),
  (248737196879666368013325577979159850020938541724336128,
    191506806071674337112751451578152823789288799021826048,
    183479228863980756343356417065392651636854975479676928,
    183507591208308077302102903744738647837989218318024704)]
def epValsB : List (Nat × Nat × Nat × Nat) := [
  (248737196879666368013325577979159850020938541724336128,
    191506806071674337112751451578152823789288799021826048,
    183479228863980756343356417065392651636854975479676928,
    183507591208308077302102903744738647837989218318024704),
  (175106414758779378982687959384806022059279109842796544,
    120428184418002185542283612171662763668919150842511360,
    109996432289239604079713909104406997217994880906191104,
    110013455798016695103929082419656836724513970619072128),
  (155250218770119865869073603417258882642556698338263040,
    98277186979377644679818664110187483832531190637391552,
    90327061120672063258397718409625872429951624648605769,
    90354217858764523269364633155242980856816769906107824),
  (161874057362814589294500049839445099885824864746995712,
    106350030894421191850714467310893614851935442305111552,
    99473964333233473916106350707890893208500320693340752,
    100040167823119878494287212747121589166541470205145044),
  (133464002617218263260616928585036700833746823347175424,
    70360268224676479549018099671133256836258683989478144,
    67016146987553219044984658122354256651916344621055279,
    67324968228199002188999163050819369365549520063777266),
  (146411610185864522555542632885230886163801522143494144,
    90253633335276588352142168887387868286242160315083776,
    79702692243930964744582785533506956813740292262231316,
    80583275234161180487620098821457481569551063481650086),
  (165952664943330772091239848919640774706317257225535488,
    104387399134369193400859727475715432342198983283552256,
    98623198088814055032820497812524256500249335358762560,
    98961646843336761693922824031632589548553432792534912),
  (253024465326027360551690104097806502360960532089929728,
    193689632204420563058076946824359103667338216078311424,
    188664232735593401544291076444624547088173725343547392,
    189228703880124008294738890259004801245929468885204992)]

/-- The four checks of one rank; `v` is the entry of the list. -/
theorem ep_row {c : Color} {r : Nat} {cc : Nat → Nat → Nat → Nat → Nat}
    {L : List (Nat × Nat × Nat × Nat)} {v0 v1 v2 v3 : Nat} (hv : L.getD r (0, 0, 0, 0) = (v0, v1, v2, v3))
    (h0 : epOK c r [0] cc v0 = true) (h1 : epOK c r [1] cc v1 = true)
    (h2 : epOK c r [2] cc v2 = true) (h3 : epOK c r [3] cc v3 = true) :
    epOK c r [0] cc (L.getD r (0, 0, 0, 0)).1 = true ∧
    epOK c r [1] cc (L.getD r (0, 0, 0, 0)).2.1 = true ∧
    epOK c r [2] cc (L.getD r (0, 0, 0, 0)).2.2.1 = true ∧
    epOK c r [3] cc (L.getD r (0, 0, 0, 0)).2.2.2 = true := by
  rw [hv]; exact ⟨h0, h1, h2, h3⟩

theorem epVals_white : EpVals .white epValsW := by
  intro r hr
  match r, hr with
  | 0, _ => exact ep_row rfl ep0a_white ep0b_white ep0c_white ep0d_white
  | 1, _ => exact ep_row rfl ep1a_white ep1b_white ep1c_white ep1d_white
  | 2, _ => exact ep_row rfl ep2a_white ep2b_white ep2c_white ep2d_white
  | 3, _ => exact ep_row rfl ep3a_white ep3b_white ep3c_white ep3d_white
  | 4, _ => exact ep_row rfl ep4a_white ep4b_white ep4c_white ep4d_white
  | 5, _ => exact ep_row rfl ep5a_white ep5b_white ep5c_white ep5d_white
  | 6, _ => exact ep_row rfl ep6a_white ep6b_white ep6c_white ep6d_white
  | 7, _ => exact ep_row rfl ep7a_white ep7b_white ep7c_white ep7d_white
  | n + 8, h => exact absurd h (by omega)

theorem epVals_black : EpVals .black epValsB := by
  intro r hr
  match r, hr with
  | 0, _ => exact ep_row rfl ep0a_black ep0b_black ep0c_black ep0d_black
  | 1, _ => exact ep_row rfl ep1a_black ep1b_black ep1c_black ep1d_black
  | 2, _ => exact ep_row rfl ep2a_black ep2b_black ep2c_black ep2d_black
  | 3, _ => exact ep_row rfl ep3a_black ep3b_black ep3c_black ep3d_black
  | 4, _ => exact ep_row rfl ep4a_black ep4b_black ep4c_black ep4d_black
  | 5, _ => exact ep_row rfl ep5a_black ep5b_black ep5c_black ep5d_black
  | 6, _ => exact ep_row rfl ep6a_black ep6b_black ep6c_black ep6d_black
  | 7, _ => exact ep_row rfl ep7a_black ep7b_black ep7c_black ep7d_black
  | n + 8, h => exact absurd h (by omega)

/-- Positions after a double step of one color, without castling rights. -/
def epSpecialN : Nat := 7735017344463061761350327405248895581846162

theorem epPos_le (c : Color) : CardLE (EpPos c) epSpecialN := by
  cases c
  · exact (epPos_card _ _ epVals_white).mono (fun _ h => h) (by decide +kernel)
  · exact (epPos_card _ _ epVals_black).mono (fun _ h => h) (by decide +kernel)

theorem restN_eq : restN = 17747833994330093266352241980838747282373662 +
    (224424781247801500730165376068455479444234 + 224421959509127241044391214728266964017396) := by
  unfold restN classes
  rw [S_append, S_append]
  exact congr (congrArg _ rest0) (congr (congrArg _ rest1) rest2)

theorem special_card : CardLE (fun p => Inv p ∧ Special p)
    33666715424013145530827453382133260889527616 := by
  refine (rest_card.or ((epPos_le .white).or (epPos_le .black))).mono
    (fun p h => special_split h.1 h.2) ?_
  rw [restN_eq]
  decide +kernel

theorem plain_split {p : Position} (h : Inv p) (hs : ¬ Special p) :
    PlainSafe .white p ∨ PlainSafe .black p := by
  have hc : p.castling = noCas := Classical.byContradiction fun h => hs (Or.inl h)
  have he : p.ep = none := Classical.byContradiction fun h => hs (Or.inr h)
  have hP : PlainSafe p.turn p := ⟨rfl, hc, he, h.board, h.safe⟩
  cases ht : p.turn with
  | white => rw [ht] at hP; exact Or.inl hP
  | black => rw [ht] at hP; exact Or.inr hP

/-- Any bound `N` for the plain positions satisfying `P` gives a bound for all positions
satisfying `P`. -/
theorem card_of_plain {P : Position → Prop} (hP : ∀ p, P p → Inv p) {N : Nat}
    (h : CardLE (fun p => P p ∧ ¬ Special p) N) :
    CardLE P (N + 33666715424013145530827453382133260889527616) := by
  refine (h.or special_card).mono (fun p hp => ?_) (Nat.le_refl _)
  by_cases hs : Special p
  · exact Or.inr ⟨hP p hp, hs⟩
  · exact Or.inl ⟨hp, hs⟩

theorem inv_card3 : CardLE Inv 1400306986842889221938821583220425915361075558 := by
  refine (card_of_plain (P := Inv) (fun _ h => h)
    (((plain_card .white).or (plain_card .black)).mono (fun p h => plain_split h.1 h.2)
      (Nat.le_refl _))).mono (fun _ h => h) (by decide +kernel)

end Chess.Count

namespace Chess

/-- At most `33666715424013145530827453382133260889527616` (about 3.37e43) reachable positions have a
castling right or an en passant target. -/
theorem reachable_special_card : ∃ f : {p : Position // Reachable p ∧
      (p.castling ≠ ⟨false, false, false, false⟩ ∨ p.ep ≠ none)} →
    Fin 33666715424013145530827453382133260889527616, Function.Injective f :=
  (Count.special_card.mono (P := fun p => Reachable p ∧
    (p.castling ≠ ⟨false, false, false, false⟩ ∨ p.ep ≠ none))
    (fun _ h => ⟨reachable_inv h.1, h.2⟩) (Nat.le_refl _)).fin

/-- At most `1400306986842889221938821583220425915361075558` (about 1.40e45) positions satisfy `Inv`. -/
theorem inv_card_special : ∃ f : {p : Position // Inv p} →
    Fin 1400306986842889221938821583220425915361075558, Function.Injective f :=
  Count.inv_card3.fin

/-- At most `1400306986842889221938821583220425915361075558` (about 1.40e45) chess positions are
reachable from the initial position by legal moves. -/
theorem reachable_card_special : ∃ f : {p : Position // Reachable p} →
    Fin 1400306986842889221938821583220425915361075558, Function.Injective f :=
  (Count.inv_card3.mono (P := Reachable) (fun _ h => reachable_inv h) (Nat.le_refl _)).fin

end Chess
