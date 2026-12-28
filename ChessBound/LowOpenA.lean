import ChessBound.LowGame

/-! A game of 358 plies from the initial position to an image of the first position of the
family. The last segment is a loop that changes the parity. -/

set_option Elab.async false

namespace Chess.Low

/-- The position after 20 plies. -/
def posA0 : Nat :=
  3318443965904292305683063717843646198057421585054093515160018903141760563021092

theorem reachA0 : Reachable (dec posA0) := play_next reach_initial (l := [
  ⟨15, 31, none⟩, ⟨54, 38, none⟩, ⟨31, 38, none⟩, ⟨53, 37, none⟩, ⟨12, 28, none⟩,
  ⟨48, 32, none⟩, ⟨28, 37, none⟩, ⟨51, 35, none⟩, ⟨9, 25, none⟩, ⟨32, 25, none⟩,
  ⟨10, 26, none⟩, ⟨35, 26, none⟩, ⟨6, 21, none⟩, ⟨49, 41, none⟩, ⟨7, 31, none⟩,
  ⟨26, 18, none⟩, ⟨2, 9, none⟩, ⟨50, 42, none⟩, ⟨3, 2, none⟩, ⟨42, 34, none⟩])
  (by decide +kernel)

/-- The position after 40 plies. -/
def posA1 : Nat :=
  3318443962441622098742952999565784256048752756128087814569784922067234817705252

theorem reachA1 : Reachable (dec posA1) := play_next reachA0 (l := [
  ⟨31, 7, none⟩, ⟨52, 44, none⟩, ⟨7, 31, none⟩, ⟨34, 26, none⟩, ⟨31, 47, none⟩,
  ⟨41, 33, none⟩, ⟨47, 31, none⟩, ⟨25, 17, none⟩, ⟨21, 27, none⟩, ⟨44, 36, none⟩,
  ⟨27, 42, none⟩, ⟨33, 25, none⟩, ⟨31, 23, none⟩, ⟨36, 28, none⟩, ⟨42, 52, none⟩,
  ⟨28, 20, none⟩, ⟨23, 22, none⟩, ⟨57, 40, none⟩, ⟨13, 21, none⟩, ⟨55, 47, none⟩])
  (by decide +kernel)

/-- The position after 60 plies. -/
def posA2 : Nat :=
  1856314413725408541495550317736562741943048587035755724167172469271872016876864

theorem reachA2 : Reachable (dec posA2) := play_next reachA1 (l := [
  ⟨52, 46, none⟩, ⟨47, 39, none⟩, ⟨1, 16, none⟩, ⟨39, 31, none⟩, ⟨16, 1, none⟩,
  ⟨31, 23, none⟩, ⟨1, 16, none⟩, ⟨23, 15, none⟩, ⟨16, 1, none⟩, ⟨15, 7, some .queen⟩,
  ⟨1, 16, none⟩, ⟨7, 23, none⟩, ⟨0, 1, none⟩, ⟨61, 43, none⟩, ⟨21, 29, none⟩,
  ⟨40, 34, none⟩, ⟨11, 19, none⟩, ⟨63, 47, none⟩, ⟨37, 45, none⟩, ⟨43, 57, none⟩])
  (by decide +kernel)

/-- The position after 80 plies. -/
def posA3 : Nat :=
  1852751249138954268138101504810457320476887414845505827537590631242232159944704

theorem reachA3 : Reachable (dec posA3) := play_next reachA2 (l := [
  ⟨19, 27, none⟩, ⟨23, 7, none⟩, ⟨29, 37, none⟩, ⟨59, 41, none⟩, ⟨27, 35, none⟩,
  ⟨34, 51, none⟩, ⟨35, 43, none⟩, ⟨58, 40, none⟩, ⟨2, 11, none⟩, ⟨62, 52, none⟩,
  ⟨46, 61, none⟩, ⟨41, 49, none⟩, ⟨38, 46, none⟩, ⟨51, 36, none⟩, ⟨1, 3, none⟩,
  ⟨49, 50, none⟩, ⟨16, 33, none⟩, ⟨50, 58, none⟩, ⟨22, 38, none⟩, ⟨7, 15, none⟩])
  (by decide +kernel)

/-- The position after 100 plies. -/
def posA4 : Nat :=
  1856313199018104162498210500963817067504047198241475764563294697018169138479104

theorem reachA4 : Reachable (dec posA4) := play_next reachA3 (l := [
  ⟨14, 22, none⟩, ⟨57, 48, none⟩, ⟨22, 30, none⟩, ⟨52, 62, none⟩, ⟨11, 19, none⟩,
  ⟨15, 39, none⟩, ⟨61, 44, none⟩, ⟨39, 15, none⟩, ⟨19, 35, none⟩, ⟨47, 31, none⟩,
  ⟨35, 21, none⟩, ⟨48, 57, none⟩, ⟨3, 19, none⟩, ⟨58, 51, none⟩, ⟨21, 22, none⟩,
  ⟨51, 42, none⟩, ⟨38, 39, none⟩, ⟨36, 53, none⟩, ⟨30, 38, none⟩, ⟨40, 58, none⟩])
  (by decide +kernel)

/-- The position after 120 plies. -/
def posA5 : Nat :=
  61535815571209445888213782952629373233872505668368735569435279319762132664323

theorem reachA5 : Reachable (dec posA5) := play_next reachA4 (l := [
  ⟨19, 35, none⟩, ⟨42, 50, none⟩, ⟨39, 47, none⟩, ⟨53, 63, none⟩, ⟨35, 27, none⟩,
  ⟨58, 51, none⟩, ⟨44, 34, none⟩, ⟨31, 23, none⟩, ⟨9, 0, none⟩, ⟨50, 59, none⟩,
  ⟨34, 40, none⟩, ⟨59, 50, none⟩, ⟨27, 35, none⟩, ⟨51, 58, none⟩, ⟨22, 21, none⟩,
  ⟨50, 54, none⟩, ⟨40, 34, none⟩, ⟨15, 9, none⟩, ⟨34, 28, none⟩, ⟨56, 48, none⟩])
  (by decide +kernel)

/-- The position after 140 plies. -/
def posA6 : Nat :=
  57918461490795764528601700399760331363633482315083248701229341078840215470083

theorem reachA6 : Reachable (dec posA6) := play_next reachA5 (l := [
  ⟨21, 12, none⟩, ⟨23, 31, none⟩, ⟨12, 14, none⟩, ⟨9, 10, none⟩, ⟨14, 22, none⟩,
  ⟨31, 23, none⟩, ⟨5, 14, none⟩, ⟨54, 52, none⟩, ⟨35, 19, none⟩, ⟨58, 51, none⟩,
  ⟨22, 21, none⟩, ⟨48, 32, none⟩, ⟨14, 7, none⟩, ⟨52, 59, none⟩, ⟨47, 31, none⟩,
  ⟨51, 42, none⟩, ⟨28, 22, none⟩, ⟨62, 52, none⟩, ⟨22, 28, none⟩, ⟨57, 48, none⟩])
  (by decide +kernel)

/-- The position after 160 plies. -/
def posA7 : Nat :=
  22420754370002900964137366349705763457431884629571884065813694300819948288

theorem reachA7 : Reachable (dec posA7) := play_next reachA6 (l := [
  ⟨31, 39, none⟩, ⟨63, 53, none⟩, ⟨21, 22, none⟩, ⟨42, 35, none⟩, ⟨22, 6, none⟩,
  ⟨10, 14, none⟩, ⟨39, 31, none⟩, ⟨53, 36, none⟩, ⟨0, 9, none⟩, ⟨48, 57, none⟩,
  ⟨31, 47, none⟩, ⟨23, 39, none⟩, ⟨9, 2, none⟩, ⟨14, 9, none⟩, ⟨7, 21, none⟩,
  ⟨32, 48, none⟩, ⟨21, 7, none⟩, ⟨9, 10, none⟩, ⟨6, 15, none⟩, ⟨48, 50, none⟩])
  (by decide +kernel)

/-- The position after 180 plies. -/
def posA8 : Nat :=
  22420754419609128607226396169084824444964171155273231330617013715094340352

theorem reachA8 : Reachable (dec posA8) := play_next reachA7 (l := [
  ⟨8, 16, none⟩, ⟨36, 53, none⟩, ⟨16, 24, none⟩, ⟨52, 58, none⟩, ⟨24, 32, none⟩,
  ⟨53, 63, none⟩, ⟨32, 40, none⟩, ⟨63, 53, none⟩, ⟨40, 48, none⟩, ⟨53, 63, none⟩,
  ⟨48, 56, some .queen⟩, ⟨58, 48, none⟩, ⟨56, 49, none⟩, ⟨48, 58, none⟩, ⟨49, 41, none⟩,
  ⟨58, 48, none⟩, ⟨7, 14, none⟩, ⟨63, 53, none⟩, ⟨14, 23, none⟩, ⟨50, 51, none⟩])
  (by decide +kernel)

/-- The position after 200 plies. -/
def posA9 : Nat :=
  22420754419353004025120662900246795330496638769677990526485289249550630912

theorem reachA9 : Reachable (dec posA9) := play_next reachA8 (l := [
  ⟨4, 5, none⟩, ⟨53, 63, none⟩, ⟨5, 6, none⟩, ⟨48, 42, none⟩, ⟨6, 7, none⟩,
  ⟨63, 53, none⟩, ⟨15, 12, none⟩, ⟨39, 31, none⟩, ⟨41, 48, none⟩, ⟨59, 41, none⟩,
  ⟨48, 40, none⟩, ⟨41, 32, none⟩, ⟨19, 27, none⟩, ⟨42, 36, none⟩, ⟨2, 11, none⟩,
  ⟨35, 42, none⟩, ⟨40, 48, none⟩, ⟨51, 49, none⟩, ⟨12, 14, none⟩, ⟨32, 59, none⟩])
  (by decide +kernel)

/-- The position after 220 plies. -/
def posA10 : Nat :=
  57896124760469559164605652925731104514748827941319188679072071185841262886912

theorem reachA10 : Reachable (dec posA10) := play_next reachA9 (l := [
  ⟨14, 15, none⟩, ⟨53, 63, none⟩, ⟨23, 30, none⟩, ⟨49, 54, none⟩, ⟨48, 34, none⟩,
  ⟨60, 51, none⟩, ⟨33, 16, none⟩, ⟨51, 58, none⟩, ⟨16, 1, none⟩, ⟨58, 49, none⟩,
  ⟨1, 16, none⟩, ⟨49, 56, none⟩, ⟨16, 33, none⟩, ⟨54, 55, none⟩, ⟨34, 41, none⟩,
  ⟨59, 58, none⟩, ⟨11, 4, none⟩, ⟨36, 21, none⟩, ⟨33, 48, none⟩, ⟨20, 12, none⟩])
  (by decide +kernel)

/-- The position after 240 plies. -/
def posA11 : Nat :=
  73223215430805398084543771452364066262555098440779084495282085373673552

theorem reachA11 : Reachable (dec posA11) := play_next reachA10 (l := [
  ⟨4, 22, none⟩, ⟨63, 53, none⟩, ⟨47, 39, none⟩, ⟨58, 51, none⟩, ⟨48, 33, none⟩,
  ⟨53, 47, none⟩, ⟨41, 34, none⟩, ⟨47, 62, none⟩, ⟨34, 36, none⟩, ⟨62, 47, none⟩,
  ⟨36, 29, none⟩, ⟨47, 53, none⟩, ⟨29, 2, none⟩, ⟨53, 47, none⟩, ⟨2, 1, none⟩,
  ⟨17, 9, none⟩, ⟨28, 13, none⟩, ⟨55, 63, none⟩, ⟨13, 28, none⟩, ⟨63, 58, none⟩])
  (by decide +kernel)

/-- The position after 260 plies. -/
def posA12 : Nat :=
  4205758545115716667189521039141328719546881563801220236168539104346192

theorem reachA12 : Reachable (dec posA12) := play_next reachA11 (l := [
  ⟨28, 13, none⟩, ⟨58, 50, none⟩, ⟨13, 28, none⟩, ⟨50, 48, none⟩, ⟨28, 34, none⟩,
  ⟨48, 16, none⟩, ⟨34, 49, none⟩, ⟨25, 17, none⟩, ⟨30, 23, none⟩, ⟨51, 59, none⟩,
  ⟨27, 35, none⟩, ⟨59, 51, none⟩, ⟨45, 53, none⟩, ⟨10, 11, none⟩, ⟨35, 34, none⟩,
  ⟨47, 62, none⟩, ⟨49, 32, none⟩, ⟨62, 45, none⟩, ⟨32, 49, none⟩, ⟨45, 35, none⟩])
  (by decide +kernel)

/-- The position after 280 plies. -/
def posA13 : Nat :=
  904629902924794939549922096953339763119027823735728007049985799020947177552

theorem reachA13 : Reachable (dec posA13) := play_next reachA12 (l := [
  ⟨49, 59, none⟩, ⟨35, 25, none⟩, ⟨34, 36, none⟩, ⟨51, 52, none⟩, ⟨37, 45, none⟩,
  ⟨16, 8, none⟩, ⟨59, 44, none⟩, ⟨8, 16, none⟩, ⟨44, 54, none⟩, ⟨16, 8, none⟩,
  ⟨54, 37, none⟩, ⟨8, 16, none⟩, ⟨37, 47, none⟩, ⟨16, 8, none⟩, ⟨47, 62, none⟩,
  ⟨52, 48, none⟩, ⟨15, 13, none⟩, ⟨8, 16, none⟩, ⟨13, 41, none⟩, ⟨16, 8, none⟩])
  (by decide +kernel)

/-- The position after 300 plies. -/
def posA14 : Nat :=
  913464138355670368432415650139997824820096630974752715141867159099426209872

theorem reachA14 : Reachable (dec posA14) := play_next reachA13 (l := [
  ⟨41, 59, none⟩, ⟨8, 16, none⟩, ⟨59, 60, none⟩, ⟨16, 8, none⟩, ⟨46, 54, none⟩,
  ⟨8, 16, none⟩, ⟨38, 46, none⟩, ⟨11, 38, none⟩, ⟨36, 44, none⟩, ⟨16, 8, none⟩,
  ⟨43, 51, none⟩, ⟨8, 16, none⟩, ⟨44, 52, none⟩, ⟨38, 36, none⟩, ⟨22, 29, none⟩,
  ⟨42, 28, none⟩, ⟨39, 38, none⟩, ⟨16, 8, none⟩, ⟨38, 14, none⟩, ⟨8, 16, none⟩])
  (by decide +kernel)

/-- The position after 320 plies. -/
def posA15 : Nat :=
  80520525489010554653089366713291320285688067097340869897863974363110343442512

theorem reachA15 : Reachable (dec posA15) := play_next reachA14 (l := [
  ⟨14, 13, none⟩, ⟨48, 34, none⟩, ⟨29, 22, none⟩, ⟨34, 20, none⟩, ⟨13, 5, none⟩,
  ⟨20, 47, none⟩, ⟨5, 13, none⟩, ⟨47, 63, none⟩, ⟨22, 29, none⟩, ⟨16, 8, none⟩,
  ⟨29, 20, none⟩, ⟨8, 16, none⟩, ⟨20, 34, none⟩, ⟨16, 8, none⟩, ⟨34, 43, none⟩,
  ⟨36, 37, none⟩, ⟨52, 44, none⟩, ⟨8, 16, none⟩, ⟨44, 52, none⟩, ⟨37, 29, none⟩])
  (by decide +kernel)

/-- The position after 340 plies. -/
def posA16 : Nat :=
  80831490572409904790538705868293357498409370852143381638793160586416978133072

theorem reachA16 : Reachable (dec posA16) := play_next reachA15 (l := [
  ⟨52, 44, none⟩, ⟨18, 10, none⟩, ⟨13, 5, none⟩, ⟨29, 20, none⟩, ⟨5, 13, none⟩,
  ⟨20, 41, none⟩, ⟨13, 5, none⟩, ⟨41, 59, none⟩, ⟨5, 13, none⟩, ⟨59, 52, none⟩,
  ⟨13, 5, none⟩, ⟨52, 61, none⟩, ⟨44, 36, none⟩, ⟨26, 18, none⟩, ⟨36, 39, none⟩,
  ⟨16, 8, none⟩, ⟨39, 34, none⟩, ⟨8, 16, none⟩, ⟨34, 26, none⟩, ⟨31, 39, none⟩])
  (by decide +kernel)

/-- The position after 352 plies. -/
def posA17 : Nat :=
  80831555707641052630015606851957289498323837776214051237742227506956381192272

theorem reachA17 : Reachable (dec posA17) := play_next reachA16 (l := [
  ⟨5, 13, none⟩, ⟨39, 34, none⟩, ⟨13, 5, none⟩, ⟨34, 58, none⟩, ⟨5, 13, none⟩,
  ⟨57, 48, none⟩, ⟨13, 5, none⟩, ⟨48, 20, none⟩, ⟨5, 13, none⟩, ⟨20, 47, none⟩,
  ⟨23, 44, none⟩, ⟨16, 8, none⟩])
  (by decide +kernel)

/-- The position after 358 plies. -/
def posA18 : Nat :=
  80831555707641052630015606851957289498323837776214051237742209492557875904592

theorem reachA18 : Reachable (dec posA18) := play_next reachA17 (l := [
  ⟨13, 5, none⟩, ⟨28, 37, none⟩, ⟨5, 13, none⟩, ⟨37, 19, none⟩, ⟨13, 5, none⟩,
  ⟨19, 28, none⟩])
  (by decide +kernel)

end Chess.Low
