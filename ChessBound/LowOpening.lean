import ChessBound.LowGame

/-! A game of 240 plies from the initial position to the first position of the family. The last
segment is a loop that changes the parity. -/

namespace Chess.Low

/-- The position after 20 plies. -/
def pos0 : Nat :=
  3318443965904289426050088408198625489115804085056588872193647376865539262907172

theorem reach0 : Reachable (dec pos0) := play_next reach_initial (l := [
  ⟨10, 26, none⟩, ⟨51, 35, none⟩, ⟨26, 35, none⟩, ⟨54, 38, none⟩, ⟨15, 31, none⟩,
  ⟨53, 37, none⟩, ⟨31, 38, none⟩, ⟨49, 33, none⟩, ⟨12, 28, none⟩, ⟨37, 28, none⟩,
  ⟨8, 24, none⟩, ⟨33, 24, none⟩, ⟨3, 12, none⟩, ⟨52, 44, none⟩, ⟨6, 21, none⟩,
  ⟨50, 42, none⟩, ⟨7, 31, none⟩, ⟨48, 40, none⟩, ⟨31, 7, none⟩, ⟨44, 36, none⟩])
  (by decide +kernel)

/-- The position after 40 plies. -/
def pos1 : Nat :=
  3318443965892494449383210000669447735918488875139026992703480220804997210047236

theorem reach1 : Reachable (dec pos1) := play_next reach0 (l := [
  ⟨21, 27, none⟩, ⟨42, 34, none⟩, ⟨7, 6, none⟩, ⟨28, 20, none⟩, ⟨27, 37, none⟩,
  ⟨55, 47, none⟩, ⟨1, 16, none⟩, ⟨47, 39, none⟩, ⟨37, 22, none⟩, ⟨39, 31, none⟩,
  ⟨16, 10, none⟩, ⟨31, 23, none⟩, ⟨10, 16, none⟩, ⟨23, 15, none⟩, ⟨16, 10, none⟩,
  ⟨15, 7, some .queen⟩, ⟨10, 16, none⟩, ⟨7, 31, none⟩, ⟨16, 10, none⟩, ⟨34, 26, none⟩])
  (by decide +kernel)

/-- The position after 60 plies. -/
def pos2 : Nat :=
  1852695907071360056981903771829816726729077223705932086674258216863688708981504

theorem reach2 : Reachable (dec pos2) := play_next reach1 (l := [
  ⟨10, 25, none⟩, ⟨40, 32, none⟩, ⟨25, 19, none⟩, ⟨36, 28, none⟩, ⟨19, 29, none⟩,
  ⟨26, 18, none⟩, ⟨29, 19, none⟩, ⟨24, 16, none⟩, ⟨0, 8, none⟩, ⟨32, 24, none⟩,
  ⟨22, 39, none⟩, ⟨63, 55, none⟩, ⟨14, 22, none⟩, ⟨61, 43, none⟩, ⟨13, 21, none⟩,
  ⟨62, 45, none⟩, ⟨38, 46, none⟩, ⟨43, 36, none⟩, ⟨35, 43, none⟩, ⟨57, 42, none⟩])
  (by decide +kernel)

/-- The position after 80 plies. -/
def pos3 : Nat :=
  22479004701479652846607376574103055682961846371614865884690978268043936512

theorem reach3 : Reachable (dec pos3) := play_next reach2 (l := [
  ⟨21, 29, none⟩, ⟨42, 48, none⟩, ⟨9, 17, none⟩, ⟨45, 51, none⟩, ⟨17, 25, none⟩,
  ⟨51, 34, none⟩, ⟨25, 33, none⟩, ⟨34, 51, none⟩, ⟨33, 41, none⟩, ⟨51, 34, none⟩,
  ⟨41, 49, none⟩, ⟨34, 51, none⟩, ⟨49, 57, some .queen⟩, ⟨51, 34, none⟩, ⟨57, 41, none⟩,
  ⟨56, 57, none⟩, ⟨19, 13, none⟩, ⟨57, 49, none⟩, ⟨13, 23, none⟩, ⟨49, 50, none⟩])
  (by decide +kernel)

/-- The position after 100 plies. -/
def pos4 : Nat :=
  21264281552125900870606667011230193458258272808689798729985925195291951872

theorem reach4 : Reachable (dec pos4) := play_next reach3 (l := [
  ⟨12, 14, none⟩, ⟨34, 17, none⟩, ⟨11, 19, none⟩, ⟨55, 51, none⟩, ⟨19, 27, none⟩,
  ⟨59, 45, none⟩, ⟨29, 37, none⟩, ⟨51, 54, none⟩, ⟨27, 35, none⟩, ⟨31, 30, none⟩,
  ⟨5, 12, none⟩, ⟨45, 52, none⟩, ⟨37, 45, none⟩, ⟨36, 29, none⟩, ⟨14, 15, none⟩,
  ⟨17, 32, none⟩, ⟨4, 5, none⟩, ⟨32, 49, none⟩, ⟨5, 14, none⟩, ⟨49, 32, none⟩])
  (by decide +kernel)

/-- The position after 120 plies. -/
def pos5 : Nat :=
  19439093158235568926524289155942788841038330769133969060209952318365631232

theorem reach5 : Reachable (dec pos5) := play_next reach4 (l := [
  ⟨14, 7, none⟩, ⟨58, 49, none⟩, ⟨23, 13, none⟩, ⟨60, 59, none⟩, ⟨13, 3, none⟩,
  ⟨59, 58, none⟩, ⟨3, 13, none⟩, ⟨58, 57, none⟩, ⟨13, 19, none⟩, ⟨57, 56, none⟩,
  ⟨19, 4, none⟩, ⟨32, 42, none⟩, ⟨4, 10, none⟩, ⟨42, 57, none⟩, ⟨12, 21, none⟩,
  ⟨48, 58, none⟩, ⟨21, 14, none⟩, ⟨58, 48, none⟩, ⟨6, 4, none⟩, ⟨52, 60, none⟩])
  (by decide +kernel)

/-- The position after 140 plies. -/
def pos6 : Nat :=
  19439093158235575204679498124150187443240429261625461161050817822644764672

theorem reach6 : Reachable (dec pos6) := play_next reach5 (l := [
  ⟨15, 31, none⟩, ⟨29, 38, none⟩, ⟨10, 27, none⟩, ⟨48, 42, none⟩, ⟨27, 21, none⟩,
  ⟨42, 25, none⟩, ⟨21, 15, none⟩, ⟨49, 42, none⟩, ⟨2, 9, none⟩, ⟨30, 44, none⟩,
  ⟨22, 30, none⟩, ⟨42, 49, none⟩, ⟨41, 33, none⟩, ⟨38, 29, none⟩, ⟨39, 22, none⟩,
  ⟨29, 36, none⟩, ⟨22, 37, none⟩, ⟨36, 27, none⟩, ⟨37, 22, none⟩, ⟨27, 48, none⟩])
  (by decide +kernel)

/-- The position after 160 plies. -/
def pos7 : Nat :=
  631833310365482284375769185961400235636595206825363689652582291255328772

theorem reach7 : Reachable (dec pos7) := play_next reach6 (l := [
  ⟨33, 51, none⟩, ⟨60, 58, none⟩, ⟨30, 38, none⟩, ⟨44, 36, none⟩, ⟨22, 12, none⟩,
  ⟨54, 55, none⟩, ⟨51, 59, none⟩, ⟨55, 51, none⟩, ⟨4, 0, none⟩, ⟨25, 19, none⟩,
  ⟨9, 2, none⟩, ⟨19, 9, none⟩, ⟨2, 11, none⟩, ⟨9, 19, none⟩, ⟨11, 4, none⟩,
  ⟨19, 34, none⟩, ⟨4, 13, none⟩, ⟨34, 17, none⟩, ⟨13, 6, none⟩, ⟨17, 34, none⟩])
  (by decide +kernel)

/-- The position after 180 plies. -/
def pos8 : Nat :=
  20543385000556412919878718550120571767806106766205723540712626234839089152

theorem reach8 : Reachable (dec pos8) := play_next reach7 (l := [
  ⟨12, 2, none⟩, ⟨34, 44, none⟩, ⟨2, 12, none⟩, ⟨44, 61, none⟩, ⟨12, 2, none⟩,
  ⟨61, 55, none⟩, ⟨2, 12, none⟩, ⟨51, 52, none⟩, ⟨31, 4, none⟩, ⟨52, 44, none⟩,
  ⟨59, 61, none⟩, ⟨58, 60, none⟩, ⟨61, 47, none⟩, ⟨60, 53, none⟩, ⟨47, 23, none⟩,
  ⟨50, 58, none⟩, ⟨23, 37, none⟩, ⟨58, 59, none⟩, ⟨0, 3, none⟩, ⟨53, 60, none⟩])
  (by decide +kernel)

/-- The position after 200 plies. -/
def pos9 : Nat :=
  79608169418054798559903574488965969105089352513471722346813200173572532027552

theorem reach9 : Reachable (dec pos9) := play_next reach8 (l := [
  ⟨43, 51, none⟩, ⟨44, 41, none⟩, ⟨35, 43, none⟩, ⟨41, 33, none⟩, ⟨12, 29, none⟩,
  ⟨59, 58, none⟩, ⟨29, 44, none⟩, ⟨33, 1, none⟩, ⟨44, 34, none⟩, ⟨58, 59, none⟩,
  ⟨8, 12, none⟩, ⟨60, 61, none⟩, ⟨12, 9, none⟩, ⟨61, 60, none⟩, ⟨46, 54, none⟩,
  ⟨36, 27, none⟩, ⟨45, 53, none⟩, ⟨27, 25, none⟩, ⟨38, 46, none⟩, ⟨60, 63, none⟩])
  (by decide +kernel)

/-- The position after 220 plies. -/
def pos10 : Nat :=
  79624809528496910609195079685349919013455212123262554900848104363627813076992

theorem reach10 : Reachable (dec pos10) := play_next reach9 (l := [
  ⟨3, 11, none⟩, ⟨25, 26, none⟩, ⟨11, 13, none⟩, ⟨18, 10, none⟩, ⟨13, 5, none⟩,
  ⟨59, 60, none⟩, ⟨5, 13, none⟩, ⟨20, 12, none⟩, ⟨13, 5, none⟩, ⟨26, 35, none⟩,
  ⟨5, 13, none⟩, ⟨35, 42, none⟩, ⟨13, 5, none⟩, ⟨42, 58, none⟩, ⟨5, 13, none⟩,
  ⟨1, 3, none⟩, ⟨13, 5, none⟩, ⟨3, 19, none⟩, ⟨5, 13, none⟩, ⟨19, 22, none⟩])
  (by decide +kernel)

/-- The position after 234 plies. -/
def pos11 : Nat :=
  79624809528496910609195079685349924588641475510697789884123511870984743288832

theorem reach11 : Reachable (dec pos11) := play_next reach10 (l := [
  ⟨4, 18, none⟩, ⟨22, 23, none⟩, ⟨18, 26, none⟩, ⟨16, 8, none⟩, ⟨13, 5, none⟩,
  ⟨24, 16, none⟩, ⟨5, 13, none⟩, ⟨28, 20, none⟩, ⟨9, 17, none⟩, ⟨23, 22, none⟩,
  ⟨17, 19, none⟩, ⟨22, 23, none⟩, ⟨19, 35, none⟩, ⟨23, 22, none⟩])
  (by decide +kernel)

/-- The position after 240 plies. -/
def pos12 : Nat :=
  79624809528496910609195079685349924588641475510697789884123493856586238001152

theorem reach12 : Reachable (dec pos12) := play_next reach11 (l := [
  ⟨13, 5, none⟩, ⟨58, 59, none⟩, ⟨5, 13, none⟩, ⟨59, 50, none⟩, ⟨13, 5, none⟩,
  ⟨50, 58, none⟩])
  (by decide +kernel)

end Chess.Low
