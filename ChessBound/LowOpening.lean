import ChessBound.LowGame

/-! A game of 277 plies from the initial position to the first position of the family. -/

namespace Chess.Low

/-- The position after 20 plies. -/
def pos0 : Nat :=
  3318443965904335500177693399502252418420358360340702288624770053392759531111172

theorem reach0 : Reachable (dec pos0) := play_next reach_initial (l := [
  ⟨15, 31, none⟩, ⟨54, 38, none⟩, ⟨31, 38, none⟩, ⟨50, 34, none⟩, ⟨11, 27, none⟩,
  ⟨48, 32, none⟩, ⟨27, 34, none⟩, ⟨52, 36, none⟩, ⟨9, 25, none⟩, ⟨32, 25, none⟩,
  ⟨13, 29, none⟩, ⟨36, 29, none⟩, ⟨7, 23, none⟩, ⟨25, 17, none⟩, ⟨3, 27, none⟩,
  ⟨51, 43, none⟩, ⟨1, 11, none⟩, ⟨43, 35, none⟩, ⟨23, 18, none⟩, ⟨49, 41, none⟩])
  (by decide +kernel)

/-- The position after 40 plies. -/
def pos1 : Nat :=
  3318443965892494449383220728291695236579308285969455653821027568669102370587396

theorem reach1 : Reachable (dec pos1) := play_next reach0 (l := [
  ⟨11, 21, none⟩, ⟨55, 47, none⟩, ⟨21, 36, none⟩, ⟨47, 39, none⟩, ⟨6, 21, none⟩,
  ⟨39, 31, none⟩, ⟨36, 30, none⟩, ⟨31, 23, none⟩, ⟨21, 31, none⟩, ⟨23, 15, none⟩,
  ⟨31, 21, none⟩, ⟨15, 7, some .queen⟩, ⟨21, 31, none⟩, ⟨7, 23, none⟩, ⟨30, 20, none⟩,
  ⟨23, 37, none⟩, ⟨20, 30, none⟩, ⟨53, 45, none⟩, ⟨27, 6, none⟩, ⟨35, 27, none⟩])
  (by decide +kernel)

/-- The position after 60 plies. -/
def pos2 : Nat :=
  1002600966169214040105428905304626242601621159448566853639318529833797074419716

theorem reach2 : Reachable (dec pos2) := play_next reach1 (l := [
  ⟨2, 9, none⟩, ⟨27, 19, none⟩, ⟨0, 2, none⟩, ⟨41, 33, none⟩, ⟨2, 0, none⟩,
  ⟨33, 25, none⟩, ⟨9, 2, none⟩, ⟨29, 21, none⟩, ⟨2, 29, none⟩, ⟨61, 43, none⟩,
  ⟨38, 46, none⟩, ⟨43, 61, none⟩, ⟨12, 20, none⟩, ⟨56, 24, none⟩, ⟨34, 42, none⟩,
  ⟨59, 43, none⟩, ⟨14, 22, none⟩, ⟨24, 48, none⟩, ⟨20, 28, none⟩, ⟨48, 49, none⟩])
  (by decide +kernel)

/-- The position after 80 plies. -/
def pos3 : Nat :=
  4798822194532912494536294689068854206339064823864746211796169661804453429252

theorem reach3 : Reachable (dec pos3) := play_next reach2 (l := [
  ⟨28, 36, none⟩, ⟨62, 47, none⟩, ⟨8, 16, none⟩, ⟨37, 38, none⟩, ⟨16, 24, none⟩,
  ⟨49, 50, none⟩, ⟨24, 32, none⟩, ⟨50, 54, none⟩, ⟨32, 40, none⟩, ⟨38, 39, none⟩,
  ⟨40, 48, none⟩, ⟨54, 49, none⟩, ⟨48, 56, some .queen⟩, ⟨43, 52, none⟩, ⟨56, 40, none⟩,
  ⟨63, 62, none⟩, ⟨36, 44, none⟩, ⟨39, 34, none⟩, ⟨40, 41, none⟩, ⟨45, 37, none⟩])
  (by decide +kernel)

/-- The position after 100 plies. -/
def pos4 : Nat :=
  4544392766331711209363546618104813085585873268021933817473332889396416872452

theorem reach4 : Reachable (dec pos4) := play_next reach3 (l := [
  ⟨30, 36, none⟩, ⟨52, 59, none⟩, ⟨22, 30, none⟩, ⟨59, 52, none⟩, ⟨30, 38, none⟩,
  ⟨52, 53, none⟩, ⟨36, 51, none⟩, ⟨34, 35, none⟩, ⟨4, 13, none⟩, ⟨57, 40, none⟩,
  ⟨13, 22, none⟩, ⟨47, 30, none⟩, ⟨5, 23, none⟩, ⟨35, 36, none⟩, ⟨6, 5, none⟩,
  ⟨36, 27, none⟩, ⟨41, 50, none⟩, ⟨61, 43, none⟩, ⟨29, 36, none⟩, ⟨53, 52, none⟩])
  (by decide +kernel)

/-- The position after 120 plies. -/
def pos5 : Nat :=
  312352334420865728763324021119498899162859068434204838346042088705550712832

theorem reach5 : Reachable (dec pos5) := play_next reach4 (l := [
  ⟨0, 24, none⟩, ⟨62, 54, none⟩, ⟨50, 57, none⟩, ⟨52, 45, none⟩, ⟨57, 48, none⟩,
  ⟨54, 52, none⟩, ⟨48, 34, none⟩, ⟨27, 26, none⟩, ⟨5, 14, none⟩, ⟨45, 63, none⟩,
  ⟨34, 20, none⟩, ⟨49, 33, none⟩, ⟨20, 6, none⟩, ⟨63, 62, none⟩, ⟨6, 5, none⟩,
  ⟨62, 63, none⟩, ⟨51, 34, none⟩, ⟨60, 59, none⟩, ⟨34, 51, none⟩, ⟨63, 61, none⟩])
  (by decide +kernel)

/-- The position after 140 plies. -/
def pos6 : Nat :=
  303518099092808623704634400793221798508532186561058109402238376981233139712

theorem reach6 : Reachable (dec pos6) := play_next reach5 (l := [
  ⟨51, 41, none⟩, ⟨43, 34, none⟩, ⟨14, 15, none⟩, ⟨52, 50, none⟩, ⟨5, 12, none⟩,
  ⟨50, 54, none⟩, ⟨24, 0, none⟩, ⟨34, 27, none⟩, ⟨23, 5, none⟩, ⟨61, 52, none⟩,
  ⟨36, 29, none⟩, ⟨27, 20, none⟩, ⟨0, 24, none⟩, ⟨52, 60, none⟩, ⟨12, 3, none⟩,
  ⟨26, 35, none⟩, ⟨3, 12, none⟩, ⟨54, 62, none⟩, ⟨31, 14, none⟩, ⟨62, 61, none⟩])
  (by decide +kernel)

/-- The position after 160 plies. -/
def pos7 : Nat :=
  2565020226292226042469483323686914063494819575263298052337828823531558797312

theorem reach7 : Reachable (dec pos7) := play_next reach6 (l := [
  ⟨24, 0, none⟩, ⟨58, 49, none⟩, ⟨0, 24, none⟩, ⟨20, 27, none⟩, ⟨41, 56, none⟩,
  ⟨33, 32, none⟩, ⟨56, 41, none⟩, ⟨30, 20, none⟩, ⟨15, 7, none⟩, ⟨40, 57, none⟩,
  ⟨7, 55, none⟩, ⟨20, 26, none⟩, ⟨22, 15, none⟩, ⟨57, 51, none⟩, ⟨15, 7, none⟩,
  ⟨32, 34, none⟩, ⟨55, 62, none⟩, ⟨35, 36, none⟩, ⟨12, 11, none⟩, ⟨27, 6, none⟩])
  (by decide +kernel)

/-- The position after 180 plies. -/
def pos8 : Nat :=
  2563699296745116641652438808162102498700405573618625897141360500909274039552

theorem reach8 : Reachable (dec pos8) := play_next reach7 (l := [
  ⟨29, 22, none⟩, ⟨37, 29, none⟩, ⟨14, 20, none⟩, ⟨34, 32, none⟩, ⟨41, 35, none⟩,
  ⟨59, 58, none⟩, ⟨20, 37, none⟩, ⟨58, 57, none⟩, ⟨35, 20, none⟩, ⟨57, 56, none⟩,
  ⟨20, 30, none⟩, ⟨51, 41, none⟩, ⟨30, 15, none⟩, ⟨6, 27, none⟩, ⟨11, 2, none⟩,
  ⟨27, 34, none⟩, ⟨37, 52, none⟩, ⟨34, 43, none⟩, ⟨52, 35, none⟩, ⟨43, 57, none⟩])
  (by decide +kernel)

/-- The position after 200 plies. -/
def pos9 : Nat :=
  2281003351871395197971987686931445140841391541501273413323806075760098149632

theorem reach9 : Reachable (dec pos9) := play_next reach8 (l := [
  ⟨35, 45, none⟩, ⟨57, 48, none⟩, ⟨45, 39, none⟩, ⟨26, 43, none⟩, ⟨39, 54, none⟩,
  ⟨43, 28, none⟩, ⟨54, 37, none⟩, ⟨28, 45, none⟩, ⟨37, 52, none⟩, ⟨45, 51, none⟩,
  ⟨52, 35, none⟩, ⟨51, 57, none⟩, ⟨22, 13, none⟩, ⟨41, 58, none⟩, ⟨13, 6, none⟩,
  ⟨58, 43, none⟩, ⟨5, 14, none⟩, ⟨61, 53, none⟩, ⟨35, 20, none⟩, ⟨53, 55, none⟩])
  (by decide +kernel)

/-- The position after 220 plies. -/
def pos10 : Nat :=
  2261568017414589975083881905956830831018486391837677402808925027651165357312

theorem reach10 : Reachable (dec pos10) := play_next reach9 (l := [
  ⟨20, 37, none⟩, ⟨55, 47, none⟩, ⟨18, 34, none⟩, ⟨47, 39, none⟩, ⟨24, 16, none⟩,
  ⟨39, 47, none⟩, ⟨46, 54, none⟩, ⟨17, 9, none⟩, ⟨16, 8, none⟩, ⟨36, 4, none⟩,
  ⟨8, 16, none⟩, ⟨4, 22, none⟩, ⟨34, 18, none⟩, ⟨25, 17, none⟩, ⟨44, 52, none⟩,
  ⟨60, 59, none⟩, ⟨16, 8, none⟩, ⟨59, 41, none⟩, ⟨8, 16, none⟩, ⟨41, 20, none⟩])
  (by decide +kernel)

/-- The position after 240 plies. -/
def pos11 : Nat :=
  3774498259636256588631382504556216378671981123966996085371597236600837

theorem reach11 : Reachable (dec pos11) := play_next reach10 (l := [
  ⟨62, 60, none⟩, ⟨43, 28, none⟩, ⟨60, 39, none⟩, ⟨28, 11, none⟩, ⟨39, 31, none⟩,
  ⟨11, 26, none⟩, ⟨38, 46, none⟩, ⟨32, 34, none⟩, ⟨2, 0, none⟩, ⟨47, 39, none⟩,
  ⟨42, 50, none⟩, ⟨26, 41, none⟩, ⟨16, 8, none⟩, ⟨21, 13, none⟩, ⟨37, 27, none⟩,
  ⟨39, 47, none⟩, ⟨27, 21, none⟩, ⟨47, 39, none⟩, ⟨21, 4, none⟩, ⟨19, 11, none⟩])
  (by decide +kernel)

/-- The position after 260 plies. -/
def pos12 : Nat :=
  3774498259636256588444310384180841017727193625083550017109280780603392

theorem reach12 : Reachable (dec pos12) := play_next reach11 (l := [
  ⟨8, 16, none⟩, ⟨41, 58, none⟩, ⟨16, 8, none⟩, ⟨58, 43, none⟩, ⟨8, 16, none⟩,
  ⟨43, 53, none⟩, ⟨16, 8, none⟩, ⟨53, 38, none⟩, ⟨8, 16, none⟩, ⟨38, 23, none⟩,
  ⟨16, 8, none⟩, ⟨29, 21, none⟩, ⟨18, 19, none⟩, ⟨39, 47, none⟩, ⟨19, 35, none⟩,
  ⟨47, 39, none⟩, ⟨35, 36, none⟩, ⟨39, 47, none⟩, ⟨0, 3, none⟩, ⟨47, 39, none⟩])
  (by decide +kernel)

/-- The position after 277 plies. -/
def pos13 : Nat :=
  115792093011814455059827573827171255273566701612954054710328874072294624985088

theorem reach13 : Reachable (dec pos13) := play_next reach12 (l := [
  ⟨3, 12, none⟩, ⟨39, 47, none⟩, ⟨12, 19, none⟩, ⟨47, 39, none⟩, ⟨19, 37, none⟩,
  ⟨39, 47, none⟩, ⟨37, 38, none⟩, ⟨34, 26, none⟩, ⟨8, 16, none⟩, ⟨26, 30, none⟩,
  ⟨10, 18, none⟩, ⟨47, 39, none⟩, ⟨18, 26, none⟩, ⟨39, 47, none⟩, ⟨26, 34, none⟩,
  ⟨47, 39, none⟩, ⟨34, 42, none⟩])
  (by decide +kernel)

end Chess.Low
