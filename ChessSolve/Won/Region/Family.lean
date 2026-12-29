import ChessSolve.Won.Region.RegEnd
import ChessSolve.Won.Region.RegC6
import ChessSolve.Won.Region.RegAk
import ChessSolve.Won.Region.RegOA
import ChessSolve.Won.Region.RegTab

/-! S7 adaptation of low2 RegYA. Move c3 into the special choices. -/

set_option Elab.async false
set_option maxRecDepth 8000

namespace Chess.WonRegion.OA
open Chess.Low

def pm : Pm := ⟨13, [(1, 1), (1, 2), (2, 1)], 13, 13, ⟨3, 2, 2, 2, 2, 2⟩⟩

def its : List (List Sq × List Opt) := [
  (A.sqs [1, 2, 8, 16, 9, 18], [
    [(1, 4), (2, 3072), (8, 48), (16, 1), (9, 1024), (18, 512)]]),
  (A.sqs [57, 58, 48, 40], [
    [(57, 3072), (58, 1), (48, 3072), (40, 1)]]),
  (A.sqs [49], [
    [(49, 3328)]]),
  (A.sqs [17, 10, 41, 50], [
    [(17, 1), (10, 1), (41, 1), (50, 1)]])]

def g : Gs := ⟨A.sqs [4, 6, 13, 15, 20, 22, 29, 31, 36, 38, 45, 47, 52, 54, 61, 63],
  A.sqs [5, 7, 12, 14, 21, 23, 28, 30, 37, 39, 44, 46, 53, 55, 60, 62],
  A.sqs [11, 25, 27, 32, 34, 43, 59], A.sqs [3, 19, 24, 26, 33, 35, 42, 51]⟩
@[reducible] def F : Fdat := ⟨A.fr, pw, pb, codes, g, its, pm, 4, 36⟩

theorem setting : Setting A.fr.G 6 3 := ⟨A.okNs, hw63, by decide, by decide, by decide⟩

theorem opn : Opn Reachable A.fr 6 K N0 N9 (F.pw ++ F.pb) F0 F.codes true false where
  has := has0
  kn := kn0
  codes := codes0
  pros := prosOK
  last := lastN9
  mask := by decide +kernel
  tmask := by decide +kernel
  nop := by decide +kernel
  sp := by decide +kernel

theorem gsOk : g.Ok A.fr.G.A0 (allD [] its) where
  nd := by decide +kernel
  la := by decide +kernel
  lb := by decide +kernel
  la' := by decide +kernel
  lb' := by decide +kernel
  dkA := by decide +kernel
  dkB := by decide +kernel
  ful := by decide +kernel
  oth := by decide +kernel

theorem okF : F.Ok 6 3 where
  its := by decide +kernel
  t1 := ⟨its[0], List.getElem_mem _, by decide +kernel⟩
  t2 := ⟨its[1], List.getElem_mem _, by decide +kernel⟩
  a99 := by decide +kernel
  gs := gsOk
  prn := by decide +kernel
  prm := by decide +kernel
  num := by decide +kernel
  win := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  kin := by decide +kernel
  kne := by decide +kernel
  mat := ⟨by decide, by decide, by decide, by decide⟩
  asw := ⟨[true, true, false, false], by decide +kernel⟩
  asb := ⟨[true, false, false, false, false], by decide +kernel⟩
  cod := by decide +kernel
  cok := ⟨by decide +kernel, by decide +kernel⟩

end Chess.WonRegion.OA
