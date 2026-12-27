import ChessBound.LowGame

/-! A game of 332 plies from the initial position to an image of the first position of the
family. The last segment is a loop that changes the parity. -/

set_option Elab.async false

namespace Chess.Low

/-- The position after 20 plies. -/
def posC0 : Nat :=
  3086859787418599244621698412469388740667464854604904734196475948651263810732800

theorem reachC0 : Reachable (dec posC0) := play_next reach_initial (l := [
  ⟨11, 27, none⟩, ⟨50, 34, none⟩, ⟨27, 34, none⟩, ⟨49, 33, none⟩, ⟨8, 24, none⟩,
  ⟨55, 39, none⟩, ⟨24, 33, none⟩, ⟨52, 36, none⟩, ⟨14, 30, none⟩, ⟨39, 30, none⟩,
  ⟨13, 29, none⟩, ⟨36, 29, none⟩, ⟨1, 18, none⟩, ⟨51, 43, none⟩, ⟨3, 11, none⟩,
  ⟨30, 22, none⟩, ⟨11, 19, none⟩, ⟨29, 21, none⟩, ⟨0, 8, none⟩, ⟨53, 45, none⟩])
  (by decide +kernel)

/-- The position after 40 plies. -/
def posC1 : Nat :=
  3086859787427024227911232505884554410761654224061031429394720166779145034269440

theorem reachC1 : Reachable (dec posC1) := play_next reachC0 (l := [
  ⟨19, 55, none⟩, ⟨43, 35, none⟩, ⟨8, 24, none⟩, ⟨35, 27, none⟩, ⟨18, 35, none⟩,
  ⟨45, 37, none⟩, ⟨35, 18, none⟩, ⟨37, 29, none⟩, ⟨24, 25, none⟩, ⟨27, 19, none⟩,
  ⟨6, 23, none⟩, ⟨48, 40, none⟩, ⟨23, 13, none⟩, ⟨40, 32, none⟩, ⟨18, 1, none⟩,
  ⟨32, 24, none⟩, ⟨1, 18, none⟩, ⟨24, 16, none⟩, ⟨13, 30, none⟩, ⟨16, 8, none⟩])
  (by decide +kernel)

/-- The position after 60 plies. -/
def posC2 : Nat :=
  1234186360214448319894589132328253362836790304183587564199923530245603901964288

theorem reachC2 : Reachable (dec posC2) := play_next reachC1 (l := [
  ⟨18, 1, none⟩, ⟨8, 0, some .queen⟩, ⟨1, 18, none⟩, ⟨0, 16, none⟩, ⟨18, 35, none⟩,
  ⟨54, 46, none⟩, ⟨55, 54, none⟩, ⟨46, 38, none⟩, ⟨2, 11, none⟩, ⟨57, 40, none⟩,
  ⟨33, 41, none⟩, ⟨16, 18, none⟩, ⟨34, 42, none⟩, ⟨18, 26, none⟩, ⟨12, 20, none⟩,
  ⟨26, 18, none⟩, ⟨20, 28, none⟩, ⟨18, 26, none⟩, ⟨9, 17, none⟩, ⟨56, 57, none⟩])
  (by decide +kernel)

/-- The position after 80 plies. -/
def posC3 : Nat :=
  231606657745564150972926258485410175295705949931549846463672930987444241039360

theorem reachC3 : Reachable (dec posC3) := play_next reachC2 (l := [
  ⟨28, 36, none⟩, ⟨62, 45, none⟩, ⟨10, 18, none⟩, ⟨61, 34, none⟩, ⟨36, 44, none⟩,
  ⟨63, 31, none⟩, ⟨11, 20, none⟩, ⟨45, 39, none⟩, ⟨54, 49, none⟩, ⟨34, 43, none⟩,
  ⟨25, 33, none⟩, ⟨43, 34, none⟩, ⟨17, 25, none⟩, ⟨39, 45, none⟩, ⟨20, 11, none⟩,
  ⟨26, 8, none⟩, ⟨18, 26, none⟩, ⟨45, 55, none⟩, ⟨35, 52, none⟩, ⟨57, 56, none⟩])
  (by decide +kernel)

/-- The position after 100 plies. -/
def posC4 : Nat :=
  248635681743419986411009482960999438192026291582793442555139614920624447488

theorem reachC4 : Reachable (dec posC4) := play_next reachC3 (l := [
  ⟨7, 6, none⟩, ⟨34, 43, none⟩, ⟨26, 34, none⟩, ⟨55, 61, none⟩, ⟨30, 20, none⟩,
  ⟨38, 30, none⟩, ⟨52, 35, none⟩, ⟨31, 47, none⟩, ⟨35, 52, none⟩, ⟨8, 24, none⟩,
  ⟨20, 3, none⟩, ⟨24, 32, none⟩, ⟨3, 18, none⟩, ⟨32, 24, none⟩, ⟨18, 3, none⟩,
  ⟨47, 45, none⟩, ⟨15, 23, none⟩, ⟨40, 50, none⟩, ⟨23, 31, none⟩, ⟨50, 40, none⟩])
  (by decide +kernel)

/-- The position after 120 plies. -/
def posC5 : Nat :=
  1152050715544112624474728361470391019426617096973250821842383288604474867712

theorem reachC5 : Reachable (dec posC5) := play_next reachC4 (l := [
  ⟨31, 39, none⟩, ⟨40, 57, none⟩, ⟨39, 47, none⟩, ⟨57, 40, none⟩, ⟨47, 55, none⟩,
  ⟨40, 57, none⟩, ⟨55, 63, some .queen⟩, ⟨57, 40, none⟩, ⟨63, 47, none⟩, ⟨59, 50, none⟩,
  ⟨47, 38, none⟩, ⟨24, 0, none⟩, ⟨33, 32, none⟩, ⟨56, 57, none⟩, ⟨25, 33, none⟩,
  ⟨45, 47, none⟩, ⟨52, 62, none⟩, ⟨0, 16, none⟩, ⟨3, 13, none⟩, ⟨16, 8, none⟩])
  (by decide +kernel)

/-- The position after 140 plies. -/
def posC6 : Nat :=
  21268594665983796121000696049110532366217836052754688546763643228349939712

theorem reachC6 : Reachable (dec posC6) := play_next reachC5 (l := [
  ⟨38, 31, none⟩, ⟨50, 53, none⟩, ⟨13, 28, none⟩, ⟨53, 54, none⟩, ⟨31, 38, none⟩,
  ⟨54, 51, none⟩, ⟨38, 36, none⟩, ⟨8, 17, none⟩, ⟨36, 54, none⟩, ⟨61, 55, none⟩,
  ⟨62, 52, none⟩, ⟨43, 50, none⟩, ⟨32, 0, none⟩, ⟨55, 38, none⟩, ⟨0, 3, none⟩,
  ⟨51, 35, none⟩, ⟨49, 56, none⟩, ⟨17, 25, none⟩, ⟨56, 49, none⟩, ⟨38, 53, none⟩])
  (by decide +kernel)

/-- The position after 160 plies. -/
def posC7 : Nat :=
  22152152418888215994250393849247993269979347845728927837166483928396088832

theorem reachC7 : Reachable (dec posC7) := play_next reachC6 (l := [
  ⟨49, 56, none⟩, ⟨47, 46, none⟩, ⟨54, 47, none⟩, ⟨35, 38, none⟩, ⟨28, 18, none⟩,
  ⟨38, 45, none⟩, ⟨18, 8, none⟩, ⟨25, 24, none⟩, ⟨11, 32, none⟩, ⟨24, 26, none⟩,
  ⟨32, 18, none⟩, ⟨53, 59, none⟩, ⟨4, 11, none⟩, ⟨40, 25, none⟩, ⟨11, 2, none⟩,
  ⟨25, 10, none⟩, ⟨52, 62, none⟩, ⟨45, 63, none⟩, ⟨62, 52, none⟩, ⟨63, 45, none⟩])
  (by decide +kernel)

/-- The position after 180 plies. -/
def posC8 : Nat :=
  22085596808184956507504583195504927309497341969256812097644818365357770272

theorem reachC8 : Reachable (dec posC8) := play_next reachC7 (l := [
  ⟨18, 25, none⟩, ⟨26, 28, none⟩, ⟨6, 14, none⟩, ⟨28, 12, none⟩, ⟨56, 40, none⟩,
  ⟨45, 53, none⟩, ⟨40, 32, none⟩, ⟨53, 62, none⟩, ⟨25, 11, none⟩, ⟨57, 49, none⟩,
  ⟨47, 55, none⟩, ⟨50, 36, none⟩, ⟨14, 6, none⟩, ⟨62, 53, none⟩, ⟨32, 40, none⟩,
  ⟨36, 57, none⟩, ⟨8, 18, none⟩, ⟨57, 50, none⟩, ⟨18, 1, none⟩, ⟨58, 51, none⟩])
  (by decide +kernel)

/-- The position after 200 plies. -/
def posC9 : Nat :=
  86844129043777493643273297209620045411373539382528630943361375420513000637952

theorem reachC9 : Reachable (dec posC9) := play_next reachC8 (l := [
  ⟨55, 31, none⟩, ⟨53, 61, none⟩, ⟨40, 32, none⟩, ⟨59, 53, none⟩, ⟨6, 14, none⟩,
  ⟨61, 62, none⟩, ⟨31, 39, none⟩, ⟨53, 47, none⟩, ⟨52, 58, none⟩, ⟨60, 61, none⟩,
  ⟨1, 16, none⟩, ⟨61, 54, none⟩, ⟨58, 52, none⟩, ⟨54, 63, none⟩, ⟨32, 56, none⟩,
  ⟨50, 43, none⟩, ⟨56, 32, none⟩, ⟨62, 53, none⟩, ⟨39, 38, none⟩, ⟨51, 58, none⟩])
  (by decide +kernel)

/-- The position after 220 plies. -/
def posC10 : Nat :=
  86844066946522369523302065893108007251519917546945398511709690118191893970982

theorem reachC10 : Reachable (dec posC10) := play_next reachC9 (l := [
  ⟨3, 4, none⟩, ⟨10, 20, none⟩, ⟨2, 1, none⟩, ⟨20, 26, none⟩, ⟨1, 0, none⟩,
  ⟨47, 62, none⟩, ⟨16, 10, none⟩, ⟨62, 45, none⟩, ⟨10, 16, none⟩, ⟨45, 28, none⟩,
  ⟨16, 1, none⟩, ⟨28, 18, none⟩, ⟨52, 62, none⟩, ⟨49, 51, none⟩, ⟨62, 47, none⟩,
  ⟨58, 49, none⟩, ⟨32, 25, none⟩, ⟨53, 55, none⟩, ⟨42, 50, none⟩, ⟨26, 16, none⟩])
  (by decide +kernel)

/-- The position after 240 plies. -/
def posC11 : Nat :=
  86844067224546818624145136090714124342181669710844515299410954232278734094342

theorem reachC11 : Reachable (dec posC11) := play_next reachC10 (l := [
  ⟨38, 39, none⟩, ⟨16, 26, none⟩, ⟨39, 15, none⟩, ⟨26, 32, none⟩, ⟨15, 6, none⟩,
  ⟨43, 36, none⟩, ⟨1, 16, none⟩, ⟨36, 27, none⟩, ⟨16, 10, none⟩, ⟨49, 35, none⟩,
  ⟨4, 3, none⟩, ⟨12, 28, none⟩, ⟨34, 42, none⟩, ⟨55, 62, none⟩, ⟨10, 20, none⟩,
  ⟨62, 56, none⟩, ⟨14, 12, none⟩, ⟨46, 38, none⟩, ⟨25, 16, none⟩, ⟨38, 37, none⟩])
  (by decide +kernel)

/-- The position after 260 plies. -/
def posC12 : Nat :=
  87126762755121727689777516606598249640086098373989419925015969927335244726342

theorem reachC12 : Reachable (dec posC12) := play_next reachC11 (l := [
  ⟨3, 1, none⟩, ⟨32, 26, none⟩, ⟨41, 49, none⟩, ⟨51, 53, none⟩, ⟨20, 14, none⟩,
  ⟨53, 61, none⟩, ⟨16, 8, none⟩, ⟨26, 32, none⟩, ⟨33, 41, none⟩, ⟨37, 38, none⟩,
  ⟨11, 20, none⟩, ⟨35, 17, none⟩, ⟨47, 37, none⟩, ⟨38, 39, none⟩, ⟨37, 54, none⟩,
  ⟨39, 23, none⟩, ⟨8, 16, none⟩, ⟨23, 15, none⟩, ⟨16, 43, none⟩, ⟨15, 23, none⟩])
  (by decide +kernel)

/-- The position after 280 plies. -/
def posC13 : Nat :=
  87127315757337139700633559739808257169583043864203941662172884076218922827782

theorem reachC13 : Reachable (dec posC13) := play_next reachC12 (l := [
  ⟨43, 59, none⟩, ⟨17, 26, none⟩, ⟨54, 37, none⟩, ⟨26, 40, none⟩, ⟨37, 54, none⟩,
  ⟨19, 11, none⟩, ⟨1, 17, none⟩, ⟨23, 15, none⟩, ⟨14, 31, none⟩, ⟨28, 46, none⟩,
  ⟨54, 60, none⟩, ⟨15, 23, none⟩, ⟨60, 45, none⟩, ⟨23, 15, none⟩, ⟨45, 51, none⟩,
  ⟨15, 23, none⟩, ⟨51, 57, none⟩, ⟨23, 15, none⟩, ⟨12, 4, none⟩, ⟨15, 23, none⟩])
  (by decide +kernel)

/-- The position after 300 plies. -/
def posC14 : Nat :=
  87127315757337139700633559739819675148361226540015432677143795426618205275142

theorem reachC14 : Reachable (dec posC14) := play_next reachC13 (l := [
  ⟨4, 2, none⟩, ⟨23, 15, none⟩, ⟨31, 37, none⟩, ⟨15, 23, none⟩, ⟨37, 43, none⟩,
  ⟨23, 15, none⟩, ⟨43, 28, none⟩, ⟨15, 23, none⟩, ⟨28, 38, none⟩, ⟨22, 14, none⟩,
  ⟨5, 19, none⟩, ⟨30, 22, none⟩, ⟨2, 10, none⟩, ⟨32, 26, none⟩, ⟨10, 2, none⟩,
  ⟨26, 36, none⟩, ⟨2, 10, none⟩, ⟨36, 30, none⟩, ⟨10, 2, none⟩, ⟨21, 13, none⟩])
  (by decide +kernel)

/-- The position after 320 plies. -/
def posC15 : Nat :=
  87127391676547365772704754786414545150639325252775554877225276756304347529222

theorem reachC15 : Reachable (dec posC15) := play_next reachC14 (l := [
  ⟨2, 10, none⟩, ⟨46, 54, none⟩, ⟨10, 2, none⟩, ⟨54, 51, none⟩, ⟨2, 10, none⟩,
  ⟨51, 58, none⟩, ⟨19, 46, none⟩, ⟨29, 21, none⟩, ⟨46, 28, none⟩, ⟨23, 15, none⟩,
  ⟨44, 52, none⟩, ⟨15, 23, none⟩, ⟨20, 29, none⟩, ⟨23, 15, none⟩, ⟨29, 43, none⟩,
  ⟨15, 23, none⟩, ⟨17, 33, none⟩, ⟨23, 15, none⟩, ⟨33, 37, none⟩, ⟨15, 23, none⟩])
  (by decide +kernel)

/-- The position after 326 plies. -/
def posC16 : Nat :=
  87127391676547365772705042129327030257107878213020940297153210139079560134662

theorem reachC16 : Reachable (dec posC16) := play_next reachC15 (l := [
  ⟨37, 29, none⟩, ⟨23, 15, none⟩, ⟨28, 37, none⟩, ⟨15, 23, none⟩, ⟨37, 44, none⟩,
  ⟨23, 15, none⟩])
  (by decide +kernel)

/-- The position after 332 plies. -/
def posC17 : Nat :=
  87127391676547365772705042129327030257107878213020940297153210134681513624582

theorem reachC17 : Reachable (dec posC17) := play_next reachC16 (l := [
  ⟨10, 2, none⟩, ⟨27, 36, none⟩, ⟨2, 10, none⟩, ⟨36, 45, none⟩, ⟨10, 2, none⟩,
  ⟨45, 27, none⟩])
  (by decide +kernel)

end Chess.Low
