import ChessBound.R5TableBadS
/-!
# The bad shapes, part 3: evaluation (kernel checks, generated list)

`vB F R`: bound for the boards with a bad shape, `M`'s king on `(F, R)`, `D`'s king on files a to d.
-/

namespace Chess.R5
open Count T

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000000
set_option Elab.async false

def vB (F R : Nat) : Nat := ([[411718521413118395685635921910654220, 20629418894502643104807391644888720006, 197354727466340525357747982084417445648, 240451613645443322443539508290344952204, 240451613645443322443539508290344952204, 197354727466340525357747982084417445648, 20629418894502643104807391644888720006, 411718521413118395685635921910654220],
  [19539747819427192087901238987670153347, 343877363334706538751786666182528528597, 2787752155932182743578621624472988324463, 3431771243896024453254579541449194993407, 3431771243896024453254579541449194993407, 2787752155932182743578621624472988324463, 343877363334706538751786666182528528597, 19539747819427192087901238987670153347],
  [183241797664680113019940648645645628533, 2352869054812152848364055289164009623862, 13592317128767599924660014484874879986261, 18036435297828770011568617384955142287503, 18036435297828770011568617384955142287503, 13592317128767599924660014484874879986261, 2352869054812152848364055289164009623862, 183241797664680113019940648645645628533],
  [202398335307566011759520122498566547228, 2962301948488322308750877526706357088741, 19977785996267088939527375159249732437487, 33198864457912430173866993649642047808057, 33198864457912430173866993649642047808057, 19977785996267088939527375159249732437487, 2962301948488322308750877526706357088741, 202398335307566011759520122498566547228],
  [43512799250035199129874183284985873129, 1825217543918956850025720168244191793802, 18324360026484780008745436642423317866300, 28356683858139570055032339299630357853058, 28356683858139570055032339299630357853058, 18324360026484780008745436642423317866300, 1825217543918956850025720168244191793802, 43512799250035199129874183284985873129],
  [17775079846134136654684861118090195751, 1353208057097556510983531945527713764252, 15460882772357884410043530481307048176381, 20265710724923098936704194416717908016284, 20265710724923098936704194416717908016284, 15460882772357884410043530481307048176381, 1353208057097556510983531945527713764252, 17775079846134136654684861118090195751],
  [1538781774229117774972398721515581404, 96280943807735939911766302991604278277, 918324955977526615768965610218735063651, 1355748248511254705522018153501353889136, 1355748248511254705522018153501353889136, 918324955977526615768965610218735063651, 96280943807735939911766302991604278277, 1538781774229117774972398721515581404],
  [25170833394091289128281833896863656, 449110699153666758066246064297014745, 3662150044473724316877527679318378636, 5459520912157888445854797493207468153, 5459520912157888445854797493207468153, 3662150044473724316877527679318378636, 449110699153666758066246064297014745, 25170833394091289128281833896863656]].getD F []).getD R 0

theorem chkH_ok : chkH = true := by decide +kernel
theorem b0_0 : Nat.ble (valW (WFk 0 0)) (vB 0 0) = true := by decide +kernel
theorem b0_1 : Nat.ble (valW (WFk 0 1)) (vB 0 1) = true := by decide +kernel
theorem b0_2 : Nat.ble (valW (WFk 0 2)) (vB 0 2) = true := by decide +kernel
theorem b0_3 : Nat.ble (valW (WFk 0 3)) (vB 0 3) = true := by decide +kernel
theorem b0_4 : Nat.ble (valW (WFk 0 4)) (vB 0 4) = true := by decide +kernel
theorem b0_5 : Nat.ble (valW (WFk 0 5)) (vB 0 5) = true := by decide +kernel
theorem b0_6 : Nat.ble (valW (WFk 0 6)) (vB 0 6) = true := by decide +kernel
theorem b0_7 : Nat.ble (valW (WFk 0 7)) (vB 0 7) = true := by decide +kernel
theorem b1_0 : Nat.ble (valW (WFk 1 0)) (vB 1 0) = true := by decide +kernel
theorem b1_1 : Nat.ble (valW (WFk 1 1)) (vB 1 1) = true := by decide +kernel
theorem b1_2 : Nat.ble (valW (WFk 1 2)) (vB 1 2) = true := by decide +kernel
theorem b1_3 : Nat.ble (valW (WFk 1 3)) (vB 1 3) = true := by decide +kernel
theorem b1_4 : Nat.ble (valW (WFk 1 4)) (vB 1 4) = true := by decide +kernel
theorem b1_5 : Nat.ble (valW (WFk 1 5)) (vB 1 5) = true := by decide +kernel
theorem b1_6 : Nat.ble (valW (WFk 1 6)) (vB 1 6) = true := by decide +kernel
theorem b1_7 : Nat.ble (valW (WFk 1 7)) (vB 1 7) = true := by decide +kernel
theorem b2_0 : Nat.ble (valW (WFk 2 0)) (vB 2 0) = true := by decide +kernel
theorem b2_1 : Nat.ble (valW (WFk 2 1)) (vB 2 1) = true := by decide +kernel
theorem b2_2 : Nat.ble (valW (WFk 2 2)) (vB 2 2) = true := by decide +kernel
theorem b2_3 : Nat.ble (valW (WFk 2 3)) (vB 2 3) = true := by decide +kernel
theorem b2_4 : Nat.ble (valW (WFk 2 4)) (vB 2 4) = true := by decide +kernel
theorem b2_5 : Nat.ble (valW (WFk 2 5)) (vB 2 5) = true := by decide +kernel
theorem b2_6 : Nat.ble (valW (WFk 2 6)) (vB 2 6) = true := by decide +kernel
theorem b2_7 : Nat.ble (valW (WFk 2 7)) (vB 2 7) = true := by decide +kernel
theorem b3_0 : Nat.ble (valW (WFk 3 0)) (vB 3 0) = true := by decide +kernel
theorem b3_1 : Nat.ble (valW (WFk 3 1)) (vB 3 1) = true := by decide +kernel
theorem b3_2 : Nat.ble (valW (WFk 3 2)) (vB 3 2) = true := by decide +kernel
theorem b3_3 : Nat.ble (valW (WFk 3 3)) (vB 3 3) = true := by decide +kernel
theorem b3_4 : Nat.ble (valW (WFk 3 4)) (vB 3 4) = true := by decide +kernel
theorem b3_5 : Nat.ble (valW (WFk 3 5)) (vB 3 5) = true := by decide +kernel
theorem b3_6 : Nat.ble (valW (WFk 3 6)) (vB 3 6) = true := by decide +kernel
theorem b3_7 : Nat.ble (valW (WFk 3 7)) (vB 3 7) = true := by decide +kernel
theorem b4_0 : Nat.ble (valW (WFk 4 0)) (vB 4 0) = true := by decide +kernel
theorem b4_1 : Nat.ble (valW (WFk 4 1)) (vB 4 1) = true := by decide +kernel
theorem b4_2 : Nat.ble (valW (WFk 4 2)) (vB 4 2) = true := by decide +kernel
theorem b4_3 : Nat.ble (valW (WFk 4 3)) (vB 4 3) = true := by decide +kernel
theorem b4_4 : Nat.ble (valW (WFk 4 4)) (vB 4 4) = true := by decide +kernel
theorem b4_5 : Nat.ble (valW (WFk 4 5)) (vB 4 5) = true := by decide +kernel
theorem b4_6 : Nat.ble (valW (WFk 4 6)) (vB 4 6) = true := by decide +kernel
theorem b4_7 : Nat.ble (valW (WFk 4 7)) (vB 4 7) = true := by decide +kernel
theorem b5_0 : Nat.ble (valW (WFk 5 0)) (vB 5 0) = true := by decide +kernel
theorem b5_1 : Nat.ble (valW (WFk 5 1)) (vB 5 1) = true := by decide +kernel
theorem b5_2 : Nat.ble (valW (WFk 5 2)) (vB 5 2) = true := by decide +kernel
theorem b5_3 : Nat.ble (valW (WFk 5 3)) (vB 5 3) = true := by decide +kernel
theorem b5_4 : Nat.ble (valW (WFk 5 4)) (vB 5 4) = true := by decide +kernel
theorem b5_5 : Nat.ble (valW (WFk 5 5)) (vB 5 5) = true := by decide +kernel
theorem b5_6 : Nat.ble (valW (WFk 5 6)) (vB 5 6) = true := by decide +kernel
theorem b5_7 : Nat.ble (valW (WFk 5 7)) (vB 5 7) = true := by decide +kernel
theorem b6_0 : Nat.ble (valW (WFk 6 0)) (vB 6 0) = true := by decide +kernel
theorem b6_1 : Nat.ble (valW (WFk 6 1)) (vB 6 1) = true := by decide +kernel
theorem b6_2 : Nat.ble (valW (WFk 6 2)) (vB 6 2) = true := by decide +kernel
theorem b6_3 : Nat.ble (valW (WFk 6 3)) (vB 6 3) = true := by decide +kernel
theorem b6_4 : Nat.ble (valW (WFk 6 4)) (vB 6 4) = true := by decide +kernel
theorem b6_5 : Nat.ble (valW (WFk 6 5)) (vB 6 5) = true := by decide +kernel
theorem b6_6 : Nat.ble (valW (WFk 6 6)) (vB 6 6) = true := by decide +kernel
theorem b6_7 : Nat.ble (valW (WFk 6 7)) (vB 6 7) = true := by decide +kernel
theorem b7_0 : Nat.ble (valW (WFk 7 0)) (vB 7 0) = true := by decide +kernel
theorem b7_1 : Nat.ble (valW (WFk 7 1)) (vB 7 1) = true := by decide +kernel
theorem b7_2 : Nat.ble (valW (WFk 7 2)) (vB 7 2) = true := by decide +kernel
theorem b7_3 : Nat.ble (valW (WFk 7 3)) (vB 7 3) = true := by decide +kernel
theorem b7_4 : Nat.ble (valW (WFk 7 4)) (vB 7 4) = true := by decide +kernel
theorem b7_5 : Nat.ble (valW (WFk 7 5)) (vB 7 5) = true := by decide +kernel
theorem b7_6 : Nat.ble (valW (WFk 7 6)) (vB 7 6) = true := by decide +kernel
theorem b7_7 : Nat.ble (valW (WFk 7 7)) (vB 7 7) = true := by decide +kernel

theorem vB_ok : ∀ F < 8, ∀ R < 8, valW (WFk F R) ≤ vB F R := by
  intro F hF R hR
  apply Nat.le_of_ble_eq_true
  match F, hF, R, hR with
  | 0, _, 0, _ => exact b0_0
  | 0, _, 1, _ => exact b0_1
  | 0, _, 2, _ => exact b0_2
  | 0, _, 3, _ => exact b0_3
  | 0, _, 4, _ => exact b0_4
  | 0, _, 5, _ => exact b0_5
  | 0, _, 6, _ => exact b0_6
  | 0, _, 7, _ => exact b0_7
  | 1, _, 0, _ => exact b1_0
  | 1, _, 1, _ => exact b1_1
  | 1, _, 2, _ => exact b1_2
  | 1, _, 3, _ => exact b1_3
  | 1, _, 4, _ => exact b1_4
  | 1, _, 5, _ => exact b1_5
  | 1, _, 6, _ => exact b1_6
  | 1, _, 7, _ => exact b1_7
  | 2, _, 0, _ => exact b2_0
  | 2, _, 1, _ => exact b2_1
  | 2, _, 2, _ => exact b2_2
  | 2, _, 3, _ => exact b2_3
  | 2, _, 4, _ => exact b2_4
  | 2, _, 5, _ => exact b2_5
  | 2, _, 6, _ => exact b2_6
  | 2, _, 7, _ => exact b2_7
  | 3, _, 0, _ => exact b3_0
  | 3, _, 1, _ => exact b3_1
  | 3, _, 2, _ => exact b3_2
  | 3, _, 3, _ => exact b3_3
  | 3, _, 4, _ => exact b3_4
  | 3, _, 5, _ => exact b3_5
  | 3, _, 6, _ => exact b3_6
  | 3, _, 7, _ => exact b3_7
  | 4, _, 0, _ => exact b4_0
  | 4, _, 1, _ => exact b4_1
  | 4, _, 2, _ => exact b4_2
  | 4, _, 3, _ => exact b4_3
  | 4, _, 4, _ => exact b4_4
  | 4, _, 5, _ => exact b4_5
  | 4, _, 6, _ => exact b4_6
  | 4, _, 7, _ => exact b4_7
  | 5, _, 0, _ => exact b5_0
  | 5, _, 1, _ => exact b5_1
  | 5, _, 2, _ => exact b5_2
  | 5, _, 3, _ => exact b5_3
  | 5, _, 4, _ => exact b5_4
  | 5, _, 5, _ => exact b5_5
  | 5, _, 6, _ => exact b5_6
  | 5, _, 7, _ => exact b5_7
  | 6, _, 0, _ => exact b6_0
  | 6, _, 1, _ => exact b6_1
  | 6, _, 2, _ => exact b6_2
  | 6, _, 3, _ => exact b6_3
  | 6, _, 4, _ => exact b6_4
  | 6, _, 5, _ => exact b6_5
  | 6, _, 6, _ => exact b6_6
  | 6, _, 7, _ => exact b6_7
  | 7, _, 0, _ => exact b7_0
  | 7, _, 1, _ => exact b7_1
  | 7, _, 2, _ => exact b7_2
  | 7, _, 3, _ => exact b7_3
  | 7, _, 4, _ => exact b7_4
  | 7, _, 5, _ => exact b7_5
  | 7, _, 6, _ => exact b7_6
  | 7, _, 7, _ => exact b7_7
  | n + 8, h, _, _ => exact absurd h (by omega)
  | _, _, n + 8, h => exact absurd h (by omega)

/-- At most this many boards in normal form with `D`'s king on files a to d have a bad shape, if the table is correct. -/
theorem bad_card' (hN : PlainOK) : CardLE BadHalf 371153683502273185451198050343055734512358 :=
  (bad_half hN chkH_ok vB vB_ok).mono (fun _ h => h) (by decide +kernel)

end Chess.R5
