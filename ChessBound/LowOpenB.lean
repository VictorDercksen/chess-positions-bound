import ChessBound.LowGame

/-! A game of 329 plies from the initial position to an image of the first position of the
family. The last segment is a loop that changes the parity. -/

set_option Elab.async false

namespace Chess.Low

/-- The position after 20 plies. -/
def posB0 : Nat :=
  3086859787417862058580018512162543284378067689129378180395538775154666608395040

theorem reachB0 : Reachable (dec posB0) := play_next reach_initial (l := [
  ⟨11, 27, none⟩, ⟨50, 34, none⟩, ⟨27, 34, none⟩, ⟨49, 33, none⟩, ⟨8, 24, none⟩,
  ⟨55, 39, none⟩, ⟨24, 33, none⟩, ⟨52, 36, none⟩, ⟨14, 30, none⟩, ⟨39, 30, none⟩,
  ⟨13, 29, none⟩, ⟨36, 29, none⟩, ⟨6, 23, none⟩, ⟨54, 46, none⟩, ⟨0, 8, none⟩,
  ⟨51, 43, none⟩, ⟨23, 6, none⟩, ⟨46, 38, none⟩, ⟨3, 35, none⟩, ⟨53, 45, none⟩])
  (by decide +kernel)

/-- The position after 40 plies. -/
def posB1 : Nat :=
  3086604081167534676480283723244150758162841626730178032229751963947324964995840

theorem reachB1 : Reachable (dec posB1) := play_next reachB0 (l := [
  ⟨35, 37, none⟩, ⟨43, 35, none⟩, ⟨1, 16, none⟩, ⟨35, 27, none⟩, ⟨6, 23, none⟩,
  ⟨27, 19, none⟩, ⟨16, 1, none⟩, ⟨29, 21, none⟩, ⟨23, 6, none⟩, ⟨30, 22, none⟩,
  ⟨1, 18, none⟩, ⟨38, 30, none⟩, ⟨8, 24, none⟩, ⟨58, 49, none⟩, ⟨34, 42, none⟩,
  ⟨61, 54, none⟩, ⟨12, 20, none⟩, ⟨57, 51, none⟩, ⟨33, 41, none⟩, ⟨59, 50, none⟩])
  (by decide +kernel)

/-- The position after 60 plies. -/
def posB2 : Nat :=
  2089254253492305240147997787524402498951527986282236006802890755233658094092292

theorem reachB2 : Reachable (dec posB2) := play_next reachB1 (l := [
  ⟨9, 17, none⟩, ⟨62, 52, none⟩, ⟨17, 25, none⟩, ⟨50, 43, none⟩, ⟨20, 28, none⟩,
  ⟨63, 23, none⟩, ⟨25, 33, none⟩, ⟨51, 57, none⟩, ⟨28, 36, none⟩, ⟨43, 44, none⟩,
  ⟨24, 0, none⟩, ⟨52, 58, none⟩, ⟨5, 14, none⟩, ⟨58, 52, none⟩, ⟨2, 9, none⟩,
  ⟨44, 62, none⟩, ⟨36, 44, none⟩, ⟨52, 35, none⟩, ⟨18, 24, none⟩, ⟨23, 39, none⟩])
  (by decide +kernel)

/-- The position after 80 plies. -/
def posB3 : Nat :=
  231606484919773235170607892497561410785013986508573246912086441562245888884736

theorem reachB3 : Reachable (dec posB3) := play_next reachB2 (l := [
  ⟨10, 18, none⟩, ⟨62, 55, none⟩, ⟨18, 26, none⟩, ⟨55, 63, none⟩, ⟨26, 34, none⟩,
  ⟨57, 51, none⟩, ⟨9, 36, none⟩, ⟨63, 47, none⟩, ⟨24, 9, none⟩, ⟨56, 59, none⟩,
  ⟨37, 38, none⟩, ⟨45, 37, none⟩, ⟨0, 3, none⟩, ⟨37, 29, none⟩, ⟨6, 23, none⟩,
  ⟨48, 40, none⟩, ⟨23, 13, none⟩, ⟨40, 32, none⟩, ⟨13, 23, none⟩, ⟨32, 24, none⟩])
  (by decide +kernel)

/-- The position after 100 plies. -/
def posB4 : Nat :=
  231605384953001199107115875269102636768310002884563379368284366632469909610500

theorem reachB4 : Reachable (dec posB4) := play_next reachB3 (l := [
  ⟨23, 13, none⟩, ⟨24, 16, none⟩, ⟨13, 23, none⟩, ⟨16, 8, none⟩, ⟨23, 6, none⟩,
  ⟨8, 0, some .queen⟩, ⟨6, 23, none⟩, ⟨0, 16, none⟩, ⟨3, 2, none⟩, ⟨59, 57, none⟩,
  ⟨2, 0, none⟩, ⟨47, 55, none⟩, ⟨23, 13, none⟩, ⟨51, 45, none⟩, ⟨13, 3, none⟩,
  ⟨45, 28, none⟩, ⟨36, 18, none⟩, ⟨54, 45, none⟩, ⟨18, 32, none⟩, ⟨55, 37, none⟩])
  (by decide +kernel)

/-- The position after 120 plies. -/
def posB5 : Nat :=
  22368559909948217249030531563498940092117163551816478535630283050001506308

theorem reachB5 : Reachable (dec posB5) := play_next reachB4 (l := [
  ⟨7, 5, none⟩, ⟨57, 59, none⟩, ⟨32, 25, none⟩, ⟨37, 36, none⟩, ⟨5, 13, none⟩,
  ⟨59, 57, none⟩, ⟨25, 18, none⟩, ⟨39, 31, none⟩, ⟨0, 2, none⟩, ⟨57, 58, none⟩,
  ⟨18, 32, none⟩, ⟨16, 24, none⟩, ⟨3, 18, none⟩, ⟨58, 59, none⟩, ⟨18, 8, none⟩,
  ⟨49, 58, none⟩, ⟨2, 0, none⟩, ⟨35, 25, none⟩, ⟨9, 3, none⟩, ⟨36, 43, none⟩])
  (by decide +kernel)

/-- The position after 140 plies. -/
def posB6 : Nat :=
  21264280494462832056547340284215202998077137197230180242113228922853654528

theorem reachB6 : Reachable (dec posB6) := play_next reachB5 (l := [
  ⟨0, 1, none⟩, ⟨43, 50, none⟩, ⟨1, 17, none⟩, ⟨59, 35, none⟩, ⟨8, 18, none⟩,
  ⟨50, 59, none⟩, ⟨38, 36, none⟩, ⟨45, 38, none⟩, ⟨13, 11, none⟩, ⟨31, 47, none⟩,
  ⟨11, 13, none⟩, ⟨59, 51, none⟩, ⟨14, 7, none⟩, ⟨47, 46, none⟩, ⟨3, 9, none⟩,
  ⟨24, 8, none⟩, ⟨13, 14, none⟩, ⟨28, 45, none⟩, ⟨18, 24, none⟩, ⟨51, 49, none⟩])
  (by decide +kernel)

/-- The position after 160 plies. -/
def posB7 : Nat :=
  4544392766327126715546122151137126923860329331292808468780059923846141452288

theorem reachB7 : Reachable (dec posB7) := play_next reachB6 (l := [
  ⟨36, 12, none⟩, ⟨35, 36, none⟩, ⟨12, 20, none⟩, ⟨45, 28, none⟩, ⟨9, 26, none⟩,
  ⟨38, 45, none⟩, ⟨14, 12, none⟩, ⟨45, 63, none⟩, ⟨12, 9, none⟩, ⟨8, 16, none⟩,
  ⟨24, 18, none⟩, ⟨16, 24, none⟩, ⟨9, 14, none⟩, ⟨49, 57, none⟩, ⟨14, 6, none⟩,
  ⟨57, 49, none⟩, ⟨17, 16, none⟩, ⟨46, 62, none⟩, ⟨18, 3, none⟩, ⟨63, 45, none⟩])
  (by decide +kernel)

/-- The position after 180 plies. -/
def posB8 : Nat :=
  69677442962317486643252603050964619829277266131747725998571855834713811853312

theorem reachB8 : Reachable (dec posB8) := play_next reachB7 (l := [
  ⟨15, 23, none⟩, ⟨28, 13, none⟩, ⟨23, 31, none⟩, ⟨13, 23, none⟩, ⟨31, 39, none⟩,
  ⟨25, 8, none⟩, ⟨39, 47, none⟩, ⟨8, 25, none⟩, ⟨47, 55, none⟩, ⟨23, 13, none⟩,
  ⟨55, 63, some .queen⟩, ⟨13, 23, none⟩, ⟨63, 47, none⟩, ⟨23, 13, none⟩, ⟨4, 11, none⟩,
  ⟨25, 10, none⟩, ⟨32, 25, none⟩, ⟨45, 54, none⟩, ⟨20, 12, none⟩, ⟨54, 63, none⟩])
  (by decide +kernel)

/-- The position after 200 plies. -/
def posB9 : Nat :=
  72391320053817084973492548012159978081911133793787979134284424842504573034592

theorem reachB9 : Reachable (dec posB9) := play_next reachB8 (l := [
  ⟨26, 9, none⟩, ⟨63, 45, none⟩, ⟨3, 20, none⟩, ⟨45, 38, none⟩, ⟨20, 26, none⟩,
  ⟨10, 27, none⟩, ⟨11, 2, none⟩, ⟨13, 23, none⟩, ⟨2, 1, none⟩, ⟨27, 10, none⟩,
  ⟨16, 17, none⟩, ⟨10, 20, none⟩, ⟨9, 3, none⟩, ⟨20, 10, none⟩, ⟨6, 5, none⟩,
  ⟨10, 27, none⟩, ⟨12, 28, none⟩, ⟨27, 37, none⟩, ⟨26, 9, none⟩, ⟨62, 63, none⟩])
  (by decide +kernel)

/-- The position after 220 plies. -/
def posB10 : Nat :=
  4544330947169666913273104961397425947101383694173929800029227539674332921862

theorem reachB10 : Reachable (dec posB10) := play_next reachB9 (l := [
  ⟨3, 13, none⟩, ⟨63, 62, none⟩, ⟨47, 45, none⟩, ⟨62, 46, none⟩, ⟨28, 4, none⟩,
  ⟨37, 27, none⟩, ⟨25, 16, none⟩, ⟨23, 6, none⟩, ⟨1, 0, none⟩, ⟨49, 55, none⟩,
  ⟨45, 37, none⟩, ⟨55, 50, none⟩, ⟨7, 14, none⟩, ⟨24, 56, none⟩, ⟨9, 26, none⟩,
  ⟨38, 47, none⟩, ⟨4, 32, none⟩, ⟨58, 51, none⟩, ⟨26, 9, none⟩, ⟨46, 62, none⟩])
  (by decide +kernel)

/-- The position after 240 plies. -/
def posB11 : Nat :=
  91367195413820059530339306406565491796330736659613549984853456873465392930822

theorem reachB11 : Reachable (dec posB11) := play_next reachB10 (l := [
  ⟨32, 18, none⟩, ⟨47, 54, none⟩, ⟨9, 3, none⟩, ⟨56, 24, none⟩, ⟨37, 55, none⟩,
  ⟨50, 57, none⟩, ⟨13, 23, none⟩, ⟨57, 50, none⟩, ⟨17, 25, none⟩, ⟨54, 63, none⟩,
  ⟨3, 9, none⟩, ⟨63, 54, none⟩, ⟨23, 13, none⟩, ⟨54, 47, none⟩, ⟨55, 28, none⟩,
  ⟨60, 61, none⟩, ⟨9, 3, none⟩, ⟨61, 54, none⟩, ⟨13, 23, none⟩, ⟨54, 63, none⟩])
  (by decide +kernel)

/-- The position after 260 plies. -/
def posB12 : Nat :=
  86844071673003811571292254479220875972572596352801001755256241359473365492742

theorem reachB12 : Reachable (dec posB12) := play_next reachB11 (l := [
  ⟨18, 11, none⟩, ⟨36, 37, none⟩, ⟨11, 12, none⟩, ⟨37, 38, none⟩, ⟨3, 20, none⟩,
  ⟨19, 11, none⟩, ⟨20, 3, none⟩, ⟨50, 57, none⟩, ⟨3, 20, none⟩, ⟨27, 37, none⟩,
  ⟨20, 35, none⟩, ⟨37, 52, none⟩, ⟨35, 45, none⟩, ⟨24, 32, none⟩, ⟨23, 13, none⟩,
  ⟨62, 61, none⟩, ⟨5, 2, none⟩, ⟨61, 53, none⟩, ⟨13, 3, none⟩, ⟨52, 46, none⟩])
  (by decide +kernel)

/-- The position after 280 plies. -/
def posB13 : Nat :=
  87126829319019835681239353978131913681331946043816407095918410128751802233862

theorem reachB13 : Reachable (dec posB13) := play_next reachB12 (l := [
  ⟨12, 5, none⟩, ⟨38, 35, none⟩, ⟨28, 36, none⟩, ⟨53, 61, none⟩, ⟨36, 39, none⟩,
  ⟨61, 53, none⟩, ⟨39, 7, none⟩, ⟨51, 58, none⟩, ⟨42, 50, none⟩, ⟨35, 51, none⟩,
  ⟨34, 42, none⟩, ⟨53, 61, none⟩, ⟨41, 49, none⟩, ⟨51, 35, none⟩, ⟨3, 9, none⟩,
  ⟨35, 34, none⟩, ⟨44, 52, none⟩, ⟨32, 24, none⟩, ⟨9, 19, none⟩, ⟨24, 3, none⟩])
  (by decide +kernel)

/-- The position after 300 plies. -/
def posB14 : Nat :=
  86844071673003993255528628301052888729050455127715244937422143311073123173382

theorem reachB14 : Reachable (dec posB14) := play_next reachB13 (l := [
  ⟨19, 13, none⟩, ⟨3, 4, none⟩, ⟨25, 9, none⟩, ⟨61, 53, none⟩, ⟨33, 41, none⟩,
  ⟨46, 31, none⟩, ⟨13, 28, none⟩, ⟨53, 61, none⟩, ⟨28, 43, none⟩, ⟨61, 53, none⟩,
  ⟨43, 33, none⟩, ⟨58, 37, none⟩, ⟨9, 1, none⟩, ⟨21, 13, none⟩, ⟨16, 9, none⟩,
  ⟨31, 46, none⟩, ⟨9, 18, none⟩, ⟨46, 36, none⟩, ⟨1, 9, none⟩, ⟨36, 19, none⟩])
  (by decide +kernel)

/-- The position after 320 plies. -/
def posB15 : Nat :=
  87126767203302714565969107665328352166285696644591598930385695228916737442822

theorem reachB15 : Reachable (dec posB15) := play_next reachB14 (l := [
  ⟨9, 1, none⟩, ⟨19, 25, none⟩, ⟨14, 28, none⟩, ⟨37, 44, none⟩, ⟨28, 55, none⟩,
  ⟨44, 37, none⟩, ⟨1, 9, none⟩, ⟨37, 19, none⟩, ⟨18, 27, none⟩, ⟨29, 21, none⟩,
  ⟨55, 62, none⟩, ⟨22, 14, none⟩, ⟨9, 8, none⟩, ⟨53, 61, none⟩, ⟨8, 40, none⟩,
  ⟨30, 22, none⟩, ⟨62, 44, none⟩, ⟨61, 53, none⟩, ⟨44, 23, none⟩, ⟨53, 61, none⟩])
  (by decide +kernel)

/-- The position after 323 plies. -/
def posB16 : Nat :=
  202918856440618910011117629883562035498153190398007551456537008125830284116998

theorem reachB16 : Reachable (dec posB16) := play_next reachB15 (l := [
  ⟨27, 36, none⟩, ⟨47, 20, none⟩, ⟨40, 48, none⟩])
  (by decide +kernel)

/-- The position after 329 plies. -/
def posB17 : Nat :=
  202636160910320188700677150525129367302923086994706761857862894328157409313798

theorem reachB17 : Reachable (dec posB17) := play_next reachB16 (l := [
  ⟨61, 53, none⟩, ⟨2, 3, none⟩, ⟨53, 61, none⟩, ⟨3, 1, none⟩, ⟨61, 53, none⟩,
  ⟨1, 2, none⟩])
  (by decide +kernel)

end Chess.Low
