import ChessBound.LowGame

/-! A game of 271 plies from the initial position to an image of the first position of the
family. The last segment is a loop that changes the parity. -/

set_option Elab.async false

namespace Chess.Low

/-- The position after 20 plies. -/
def posD0 : Nat :=
  3318443965904289426050089076199871555687727641609511002139400778901944068866852

theorem reachD0 : Reachable (dec posD0) := play_next reach_initial (l := [
  ⟨12, 28, none⟩, ⟨53, 37, none⟩, ⟨28, 37, none⟩, ⟨54, 38, none⟩, ⟨15, 31, none⟩,
  ⟨51, 35, none⟩, ⟨31, 38, none⟩, ⟨48, 32, none⟩, ⟨10, 26, none⟩, ⟨35, 26, none⟩,
  ⟨9, 25, none⟩, ⟨32, 25, none⟩, ⟨3, 12, none⟩, ⟨52, 44, none⟩, ⟨12, 30, none⟩,
  ⟨50, 42, none⟩, ⟨30, 12, none⟩, ⟨42, 34, none⟩, ⟨7, 31, none⟩, ⟨49, 41, none⟩])
  (by decide +kernel)

/-- The position after 40 plies. -/
def posD1 : Nat :=
  1462152035048968249613669040530418795933868174163760207976647876558275586949156

theorem reachD1 : Reachable (dec posD1) := play_next reachD0 (l := [
  ⟨2, 9, none⟩, ⟨41, 33, none⟩, ⟨6, 23, none⟩, ⟨26, 18, none⟩, ⟨12, 36, none⟩,
  ⟨25, 17, none⟩, ⟨36, 43, none⟩, ⟨44, 36, none⟩, ⟨43, 45, none⟩, ⟨36, 28, none⟩,
  ⟨5, 26, none⟩, ⟨28, 20, none⟩, ⟨31, 29, none⟩, ⟨33, 25, none⟩, ⟨29, 21, none⟩,
  ⟨62, 52, none⟩, ⟨14, 22, none⟩, ⟨56, 48, none⟩, ⟨22, 30, none⟩, ⟨48, 51, none⟩])
  (by decide +kernel)

/-- The position after 60 plies. -/
def posD2 : Nat :=
  1462151972933247580442188767056910111043687791779203612711635485637221556813860

theorem reachD2 : Reachable (dec posD2) := play_next reachD1 (l := [
  ⟨11, 19, none⟩, ⟨52, 35, none⟩, ⟨8, 16, none⟩, ⟨35, 50, none⟩, ⟨16, 24, none⟩,
  ⟨57, 42, none⟩, ⟨24, 32, none⟩, ⟨50, 35, none⟩, ⟨32, 40, none⟩, ⟨35, 50, none⟩,
  ⟨40, 48, none⟩, ⟨50, 35, none⟩, ⟨48, 56, some .queen⟩, ⟨42, 57, none⟩, ⟨56, 40, none⟩,
  ⟨51, 48, none⟩, ⟨19, 27, none⟩, ⟨58, 51, none⟩, ⟨38, 46, none⟩, ⟨51, 33, none⟩])
  (by decide +kernel)

/-- The position after 80 plies. -/
def posD3 : Nat :=
  463473362386493591360485434088607047941774056606127135238039904053400051253252

theorem reachD3 : Reachable (dec posD3) := play_next reachD2 (l := [
  ⟨30, 38, none⟩, ⟨59, 32, none⟩, ⟨21, 29, none⟩, ⟨32, 41, none⟩, ⟨13, 21, none⟩,
  ⟨48, 51, none⟩, ⟨40, 48, none⟩, ⟨51, 59, none⟩, ⟨1, 11, none⟩, ⟨61, 43, none⟩,
  ⟨48, 40, none⟩, ⟨35, 52, none⟩, ⟨27, 35, none⟩, ⟨63, 62, none⟩, ⟨40, 8, none⟩,
  ⟨41, 32, none⟩, ⟨29, 27, none⟩, ⟨62, 61, none⟩, ⟨21, 29, none⟩, ⟨33, 24, none⟩])
  (by decide +kernel)

/-- The position after 100 plies. -/
def posD4 : Nat :=
  467090761758459238316965690953801837426088166888476188077543380700748780535812

theorem reachD4 : Reachable (dec posD4) := play_next reachD3 (l := [
  ⟨8, 16, none⟩, ⟨32, 33, none⟩, ⟨11, 5, none⟩, ⟨57, 51, none⟩, ⟨26, 12, none⟩,
  ⟨34, 26, none⟩, ⟨27, 19, none⟩, ⟨51, 36, none⟩, ⟨19, 11, none⟩, ⟨36, 51, none⟩,
  ⟨5, 15, none⟩, ⟨51, 34, none⟩, ⟨45, 27, none⟩, ⟨52, 62, none⟩, ⟨37, 45, none⟩,
  ⟨59, 56, none⟩, ⟨29, 37, none⟩, ⟨43, 36, none⟩, ⟨35, 43, none⟩, ⟨56, 57, none⟩])
  (by decide +kernel)

/-- The position after 120 plies. -/
def posD5 : Nat :=
  3922400765202687949164155029948169816178673985045395491865034219430263275523

theorem reachD5 : Reachable (dec posD5) := play_next reachD4 (l := [
  ⟨12, 21, none⟩, ⟨33, 42, none⟩, ⟨16, 8, none⟩, ⟨34, 49, none⟩, ⟨27, 19, none⟩,
  ⟨24, 33, none⟩, ⟨19, 12, none⟩, ⟨57, 56, none⟩, ⟨11, 10, none⟩, ⟨33, 24, none⟩,
  ⟨0, 1, none⟩, ⟨42, 33, none⟩, ⟨1, 3, none⟩, ⟨33, 40, none⟩, ⟨21, 39, none⟩,
  ⟨49, 32, none⟩, ⟨9, 0, none⟩, ⟨24, 33, none⟩, ⟨23, 6, none⟩, ⟨33, 51, none⟩])
  (by decide +kernel)

/-- The position after 140 plies. -/
def posD6 : Nat :=
  303897695145173113829028007338816807252946992837970734433809914971008925763

theorem reachD6 : Reachable (dec posD6) := play_next reachD5 (l := [
  ⟨39, 30, none⟩, ⟨56, 48, none⟩, ⟨12, 19, none⟩, ⟨40, 33, none⟩, ⟨30, 21, none⟩,
  ⟨33, 35, none⟩, ⟨21, 14, none⟩, ⟨62, 52, none⟩, ⟨3, 1, none⟩, ⟨48, 40, none⟩,
  ⟨6, 12, none⟩, ⟨51, 33, none⟩, ⟨15, 5, none⟩, ⟨55, 47, none⟩, ⟨12, 2, none⟩,
  ⟨47, 39, none⟩, ⟨2, 12, none⟩, ⟨39, 31, none⟩, ⟨12, 6, none⟩, ⟨31, 23, none⟩])
  (by decide +kernel)

/-- The position after 160 plies. -/
def posD7 : Nat :=
  282695853887192507681708966489436080265518392411227687794726631857847664707

theorem reachD7 : Reachable (dec posD7) := play_next reachD6 (l := [
  ⟨6, 12, none⟩, ⟨23, 15, none⟩, ⟨12, 2, none⟩, ⟨15, 7, some .queen⟩, ⟨2, 12, none⟩,
  ⟨7, 23, none⟩, ⟨5, 22, none⟩, ⟨60, 59, none⟩, ⟨12, 6, none⟩, ⟨59, 58, none⟩,
  ⟨22, 7, none⟩, ⟨58, 57, none⟩, ⟨6, 12, none⟩, ⟨57, 56, none⟩, ⟨7, 22, none⟩,
  ⟨61, 60, none⟩, ⟨14, 28, none⟩, ⟨32, 42, none⟩, ⟨10, 11, none⟩, ⟨60, 61, none⟩])
  (by decide +kernel)

/-- The position after 180 plies. -/
def posD8 : Nat :=
  3637942743489520084548116762856568094382218113506142959098972973534107664387

theorem reachD8 : Reachable (dec posD8) := play_next reachD7 (l := [
  ⟨1, 3, none⟩, ⟨23, 63, none⟩, ⟨19, 27, none⟩, ⟨61, 57, none⟩, ⟨11, 9, none⟩,
  ⟨63, 60, none⟩, ⟨4, 5, none⟩, ⟨42, 32, none⟩, ⟨5, 6, none⟩, ⟨32, 49, none⟩,
  ⟨6, 7, none⟩, ⟨52, 62, none⟩, ⟨12, 29, none⟩, ⟨40, 16, none⟩, ⟨29, 19, none⟩,
  ⟨18, 10, none⟩, ⟨19, 29, none⟩, ⟨35, 42, none⟩, ⟨3, 11, none⟩, ⟨49, 32, none⟩])
  (by decide +kernel)

/-- The position after 200 plies. -/
def posD9 : Nat :=
  4975501185609425658018557411286007711178080988920916122845426593765213078787

theorem reachD9 : Reachable (dec posD9) := play_next reachD8 (l := [
  ⟨11, 15, none⟩, ⟨62, 52, none⟩, ⟨15, 47, none⟩, ⟨60, 62, none⟩, ⟨46, 54, none⟩,
  ⟨20, 12, none⟩, ⟨28, 35, none⟩, ⟨16, 24, none⟩, ⟨38, 46, none⟩, ⟨32, 49, none⟩,
  ⟨9, 1, none⟩, ⟨52, 58, none⟩, ⟨1, 5, none⟩, ⟨58, 48, none⟩, ⟨45, 53, none⟩,
  ⟨49, 32, none⟩, ⟨27, 11, none⟩, ⟨48, 58, none⟩, ⟨11, 2, none⟩, ⟨33, 40, none⟩])
  (by decide +kernel)

/-- The position after 220 plies. -/
def posD10 : Nat :=
  4975441658047226369796568216565671101331311182193395601235727109381259527552

theorem reachD10 : Reachable (dec posD10) := play_next reachD9 (l := [
  ⟨37, 45, none⟩, ⟨58, 41, none⟩, ⟨43, 51, none⟩, ⟨57, 58, none⟩, ⟨0, 9, none⟩,
  ⟨58, 50, none⟩, ⟨9, 16, none⟩, ⟨36, 27, none⟩, ⟨47, 55, none⟩, ⟨27, 20, none⟩,
  ⟨55, 47, none⟩, ⟨32, 49, none⟩, ⟨47, 55, none⟩, ⟨49, 34, none⟩, ⟨55, 47, none⟩,
  ⟨34, 28, none⟩, ⟨47, 55, none⟩, ⟨28, 11, none⟩, ⟨55, 47, none⟩, ⟨11, 1, none⟩])
  (by decide +kernel)

/-- The position after 240 plies. -/
def posD11 : Nat :=
  4975441658047226369796759591447487744037971321455020147354463462408578925957

theorem reachD11 : Reachable (dec posD11) := play_next reachD10 (l := [
  ⟨47, 55, none⟩, ⟨41, 58, none⟩, ⟨22, 39, none⟩, ⟨58, 43, none⟩, ⟨29, 44, none⟩,
  ⟨43, 37, none⟩, ⟨44, 34, none⟩, ⟨37, 47, none⟩, ⟨34, 44, none⟩, ⟨47, 30, none⟩,
  ⟨39, 22, none⟩, ⟨50, 58, none⟩, ⟨22, 28, none⟩, ⟨58, 50, none⟩, ⟨28, 38, none⟩,
  ⟨17, 9, none⟩, ⟨55, 47, none⟩, ⟨26, 18, none⟩, ⟨8, 0, none⟩, ⟨24, 32, none⟩])
  (by decide +kernel)

/-- The position after 260 plies. -/
def posD12 : Nat :=
  4975510675510678206053996406711027828014769044040416663666615971446924510597

theorem reachD12 : Reachable (dec posD12) := play_next reachD11 (l := [
  ⟨47, 55, none⟩, ⟨32, 34, none⟩, ⟨55, 47, none⟩, ⟨34, 26, none⟩, ⟨47, 55, none⟩,
  ⟨26, 29, none⟩, ⟨55, 47, none⟩, ⟨29, 37, none⟩, ⟨47, 55, none⟩, ⟨40, 19, none⟩,
  ⟨44, 27, none⟩, ⟨25, 17, none⟩, ⟨27, 33, none⟩, ⟨42, 49, none⟩, ⟨33, 48, none⟩,
  ⟨50, 58, none⟩, ⟨48, 42, none⟩, ⟨49, 50, none⟩, ⟨55, 47, none⟩, ⟨50, 22, none⟩])
  (by decide +kernel)

/-- The position after 265 plies. -/
def posD13 : Nat :=
  120767599919566860294843365930219019262080714022284945869625719442763975538053

theorem reachD13 : Reachable (dec posD13) := play_next reachD12 (l := [
  ⟨47, 55, none⟩, ⟨22, 4, none⟩, ⟨55, 47, none⟩, ⟨4, 3, none⟩, ⟨47, 55, none⟩])
  (by decide +kernel)

/-- The position after 271 plies. -/
def posD14 : Nat :=
  120767530902103408458585934172563151911447112922821249387790105645450090558853

theorem reachD14 : Reachable (dec posD14) := play_next reachD13 (l := [
  ⟨58, 50, none⟩, ⟨5, 6, none⟩, ⟨50, 58, none⟩, ⟨6, 4, none⟩, ⟨58, 50, none⟩,
  ⟨4, 5, none⟩])
  (by decide +kernel)

end Chess.Low
