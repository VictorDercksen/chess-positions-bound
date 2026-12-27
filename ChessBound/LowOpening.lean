import ChessBound.LowGame

/-! A game of 242 plies from the initial position to the first position of the family. The last
segment is a loop that changes the parity. -/

namespace Chess.Low

/-- The position after 20 plies. -/
def pos0 : Nat :=
  3318443965904292305683063720462657131544528542352172516014311990603652810539812

theorem reach0 : Reachable (dec pos0) := play_next reach_initial (l := [
  ⟨12, 28, none⟩, ⟨53, 37, none⟩, ⟨28, 37, none⟩, ⟨54, 38, none⟩, ⟨15, 31, none⟩,
  ⟨48, 32, none⟩, ⟨31, 38, none⟩, ⟨51, 35, none⟩, ⟨9, 25, none⟩, ⟨32, 25, none⟩,
  ⟨10, 26, none⟩, ⟨35, 26, none⟩, ⟨7, 23, none⟩, ⟨25, 17, none⟩, ⟨23, 21, none⟩,
  ⟨26, 18, none⟩, ⟨21, 22, none⟩, ⟨49, 41, none⟩, ⟨3, 21, none⟩, ⟨50, 42, none⟩])
  (by decide +kernel)

/-- The position after 40 plies. -/
def pos1 : Nat :=
  2855275608943229667688926731254953104564205957788110136971642913934180865147712

theorem reach1 : Reachable (dec pos1) := play_next reach0 (l := [
  ⟨1, 16, none⟩, ⟨55, 47, none⟩, ⟨16, 10, none⟩, ⟨47, 39, none⟩, ⟨6, 12, none⟩,
  ⟨39, 31, none⟩, ⟨12, 27, none⟩, ⟨31, 23, none⟩, ⟨10, 16, none⟩, ⟨23, 15, none⟩,
  ⟨16, 10, none⟩, ⟨15, 7, some .queen⟩, ⟨27, 12, none⟩, ⟨7, 23, none⟩, ⟨21, 29, none⟩,
  ⟨42, 34, none⟩, ⟨0, 1, none⟩, ⟨52, 44, none⟩, ⟨22, 20, none⟩, ⟨34, 26, none⟩])
  (by decide +kernel)

/-- The position after 60 plies. -/
def pos2 : Nat :=
  1002600962718340865705801541572145985461077471198079576983708887431240276640576

theorem reach2 : Reachable (dec pos2) := play_next reach1 (l := [
  ⟨29, 50, none⟩, ⟨41, 33, none⟩, ⟨50, 54, none⟩, ⟨33, 25, none⟩, ⟨54, 55, none⟩,
  ⟨44, 36, none⟩, ⟨55, 50, none⟩, ⟨36, 28, none⟩, ⟨50, 15, none⟩, ⟨59, 41, none⟩,
  ⟨38, 46, none⟩, ⟨57, 42, none⟩, ⟨14, 22, none⟩, ⟨41, 59, none⟩, ⟨11, 19, none⟩,
  ⟨59, 43, none⟩, ⟨37, 45, none⟩, ⟨56, 32, none⟩, ⟨13, 21, none⟩, ⟨23, 39, none⟩])
  (by decide +kernel)

/-- The position after 80 plies. -/
def pos3 : Nat :=
  1002600962718340865705801538586298364791888548449285870004730028284917373207360

theorem reach3 : Reachable (dec pos3) := play_next reach2 (l := [
  ⟨19, 27, none⟩, ⟨32, 36, none⟩, ⟨27, 35, none⟩, ⟨42, 27, none⟩, ⟨8, 16, none⟩,
  ⟨27, 44, none⟩, ⟨16, 24, none⟩, ⟨44, 50, none⟩, ⟨24, 32, none⟩, ⟨50, 44, none⟩,
  ⟨32, 40, none⟩, ⟨44, 27, none⟩, ⟨40, 48, none⟩, ⟨27, 33, none⟩, ⟨48, 56, some .queen⟩,
  ⟨33, 50, none⟩, ⟨56, 40, none⟩, ⟨50, 33, none⟩, ⟨4, 13, none⟩, ⟨33, 27, none⟩])
  (by decide +kernel)

/-- The position after 100 plies. -/
def pos4 : Nat :=
  276904965245404423421042978797050409322308837069640181630451009721542554432

theorem reach4 : Reachable (dec pos4) := play_next reach3 (l := [
  ⟨13, 14, none⟩, ⟨62, 47, none⟩, ⟨14, 7, none⟩, ⟨47, 37, none⟩, ⟨22, 30, none⟩,
  ⟨58, 49, none⟩, ⟨21, 29, none⟩, ⟨36, 44, none⟩, ⟨30, 38, none⟩, ⟨63, 55, none⟩,
  ⟨5, 14, none⟩, ⟨43, 59, none⟩, ⟨35, 43, none⟩, ⟨55, 53, none⟩, ⟨12, 6, none⟩,
  ⟨39, 12, none⟩, ⟨10, 4, none⟩, ⟨12, 3, none⟩, ⟨40, 48, none⟩, ⟨49, 58, none⟩])
  (by decide +kernel)

/-- The position after 120 plies. -/
def pos5 : Nat :=
  3894130931370787866070825657755313952258931957181763713373162125902823424832

theorem reach5 : Reachable (dec pos5) := play_next reach4 (l := [
  ⟨15, 31, none⟩, ⟨53, 51, none⟩, ⟨20, 21, none⟩, ⟨28, 20, none⟩, ⟨31, 63, none⟩,
  ⟨37, 47, none⟩, ⟨29, 37, none⟩, ⟨3, 11, none⟩, ⟨63, 54, none⟩, ⟨27, 10, none⟩,
  ⟨4, 19, none⟩, ⟨59, 52, none⟩, ⟨19, 4, none⟩, ⟨52, 53, none⟩, ⟨48, 50, none⟩,
  ⟨58, 49, none⟩, ⟨50, 41, none⟩, ⟨49, 40, none⟩, ⟨41, 50, none⟩, ⟨47, 62, none⟩])
  (by decide +kernel)

/-- The position after 140 plies. -/
def pos6 : Nat :=
  254426300919849552954414733324550500560168117510281366427796488803269497672

theorem reach6 : Reachable (dec pos6) := play_next reach5 (l := [
  ⟨54, 63, none⟩, ⟨10, 0, none⟩, ⟨63, 31, none⟩, ⟨51, 52, none⟩, ⟨50, 34, none⟩,
  ⟨11, 9, none⟩, ⟨6, 12, none⟩, ⟨44, 28, none⟩, ⟨34, 35, none⟩, ⟨52, 36, none⟩,
  ⟨35, 3, none⟩, ⟨60, 59, none⟩, ⟨12, 6, none⟩, ⟨59, 58, none⟩, ⟨4, 10, none⟩,
  ⟨58, 57, none⟩, ⟨6, 23, none⟩, ⟨57, 56, none⟩, ⟨31, 29, none⟩, ⟨62, 47, none⟩])
  (by decide +kernel)

/-- The position after 160 plies. -/
def pos7 : Nat :=
  1215591104195928812519234507725713589396350936011231789472077202743088927552

theorem reach7 : Reachable (dec pos7) := play_next reach6 (l := [
  ⟨43, 51, none⟩, ⟨47, 30, none⟩, ⟨46, 54, none⟩, ⟨36, 44, none⟩, ⟨38, 46, none⟩,
  ⟨61, 52, none⟩, ⟨10, 16, none⟩, ⟨53, 61, none⟩, ⟨23, 38, none⟩, ⟨0, 10, none⟩,
  ⟨16, 33, none⟩, ⟨10, 0, none⟩, ⟨33, 43, none⟩, ⟨0, 10, none⟩, ⟨43, 53, none⟩,
  ⟨30, 36, none⟩, ⟨53, 47, none⟩, ⟨10, 16, none⟩, ⟨47, 62, none⟩, ⟨9, 11, none⟩])
  (by decide +kernel)

/-- The position after 180 plies. -/
def pos8 : Nat :=
  1219124798325485581178401089562103683879769583840285676413667227173285548032

theorem reach8 : Reachable (dec pos8) := play_next reach7 (l := [
  ⟨38, 53, none⟩, ⟨16, 33, none⟩, ⟨53, 59, none⟩, ⟨11, 43, none⟩, ⟨21, 22, none⟩,
  ⟨43, 35, none⟩, ⟨59, 53, none⟩, ⟨33, 16, none⟩, ⟨53, 43, none⟩, ⟨36, 21, none⟩,
  ⟨43, 60, none⟩, ⟨18, 10, none⟩, ⟨22, 23, none⟩, ⟨26, 18, none⟩, ⟨23, 15, none⟩,
  ⟨21, 31, none⟩, ⟨2, 11, none⟩, ⟨40, 33, none⟩, ⟨1, 9, none⟩, ⟨20, 12, none⟩])
  (by decide +kernel)

/-- The position after 200 plies. -/
def pos9 : Nat :=
  908235634137184268347756813062912989898090845480254778601707566054238302272

theorem reach9 : Reachable (dec pos9) := play_next reach8 (l := [
  ⟨29, 47, none⟩, ⟨16, 26, none⟩, ⟨3, 2, none⟩, ⟨26, 36, none⟩, ⟨47, 39, none⟩,
  ⟨36, 21, none⟩, ⟨11, 4, none⟩, ⟨52, 34, none⟩, ⟨9, 1, none⟩, ⟨35, 3, none⟩,
  ⟨2, 29, none⟩, ⟨61, 52, none⟩, ⟨29, 30, none⟩, ⟨52, 59, none⟩, ⟨30, 29, none⟩,
  ⟨59, 58, none⟩, ⟨45, 53, none⟩, ⟨44, 40, none⟩, ⟨37, 45, none⟩, ⟨40, 24, none⟩])
  (by decide +kernel)

/-- The position after 220 plies. -/
def pos10 : Nat :=
  1049583399319455014714707955579545138845157113329575126930191852734565778752

theorem reach10 : Reachable (dec pos10) := play_next reach9 (l := [
  ⟨14, 23, none⟩, ⟨24, 40, none⟩, ⟨23, 44, none⟩, ⟨40, 16, none⟩, ⟨29, 43, none⟩,
  ⟨16, 8, none⟩, ⟨43, 61, none⟩, ⟨8, 16, none⟩, ⟨15, 14, none⟩, ⟨16, 8, none⟩,
  ⟨14, 38, none⟩, ⟨8, 16, none⟩, ⟨38, 35, none⟩, ⟨28, 29, none⟩, ⟨39, 47, none⟩,
  ⟨29, 26, none⟩, ⟨47, 29, none⟩, ⟨17, 9, none⟩, ⟨29, 2, none⟩, ⟨3, 11, none⟩])
  (by decide +kernel)

/-- The position after 236 plies. -/
def pos11 : Nat :=
  80656644749974347403109981444003859497778734241452582290636392013177439649792

theorem reach11 : Reachable (dec pos11) := play_next reach10 (l := [
  ⟨2, 3, none⟩, ⟨11, 47, none⟩, ⟨3, 19, none⟩, ⟨47, 63, none⟩, ⟨4, 13, none⟩,
  ⟨16, 8, none⟩, ⟨13, 27, none⟩, ⟨25, 17, none⟩, ⟨1, 5, none⟩, ⟨8, 16, none⟩,
  ⟨19, 20, none⟩, ⟨16, 8, none⟩, ⟨20, 36, none⟩, ⟨8, 16, none⟩, ⟨36, 50, none⟩,
  ⟨16, 8, none⟩])
  (by decide +kernel)

/-- The position after 242 plies. -/
def pos12 : Nat :=
  80656644749974347403109981444003859497778734241452582290636410027575944937472

theorem reach12 : Reachable (dec pos12) := play_next reach11 (l := [
  ⟨5, 13, none⟩, ⟨26, 25, none⟩, ⟨13, 5, none⟩, ⟨25, 24, none⟩, ⟨5, 13, none⟩,
  ⟨24, 26, none⟩])
  (by decide +kernel)

end Chess.Low
