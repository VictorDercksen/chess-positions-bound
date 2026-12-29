import ChessBound.R6CfEnd
/-! # Colour-free rows, `cS`: at most one checker, 19 to 26 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cS19_0 : chkL tlX cS XL19 19 [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] = true := by decide +kernel
theorem cS19_1 : chkL tlX cS XL19 19 [18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] = true := by decide +kernel
theorem cS19_2 : chkL tlX cS XL19 19 [45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] = true := by decide +kernel
theorem cS19_3 : chkL tlX cS XL19 19 [65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] = true := by decide +kernel
theorem cS19_4 : chkL tlX cS XL19 19 [95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] = true := by decide +kernel
theorem cS19_5 : chkL tlX cS XL19 19 [135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] = true := by decide +kernel
theorem cS19_6 : chkL tlX cS XL19 19 [180,181,182,183,189,190,191,198,199,207] = true := by decide +kernel
theorem rcS19 : ∀ v < 225, 19 + sz v + (cS).μ ≤ 26 → chkR cS XL19 (sz v) v (19 + sz v + (cS).μ) (nth tlX [] (19 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] ++ ([18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] ++ ([45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] ++ ([65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] ++ ([95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] ++ ([135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] ++ ([180,181,182,183,189,190,191,198,199,207]))))))) (chkL_app cS19_0 (chkL_app cS19_1 (chkL_app cS19_2 (chkL_app cS19_3 (chkL_app cS19_4 (chkL_app cS19_5 (cS19_6))))))) (by decide +kernel)

theorem cS20_0 : chkL tlX cS XL20 20 [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] = true := by decide +kernel
theorem cS20_1 : chkL tlX cS XL20 20 [20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] = true := by decide +kernel
theorem cS20_2 : chkL tlX cS XL20 20 [50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] = true := by decide +kernel
theorem cS20_3 : chkL tlX cS XL20 20 [90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] = true := by decide +kernel
theorem cS20_4 : chkL tlX cS XL20 20 [135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] = true := by decide +kernel
theorem cS20_5 : chkL tlX cS XL20 20 [198] = true := by decide +kernel
theorem rcS20 : ∀ v < 225, 20 + sz v + (cS).μ ≤ 26 → chkR cS XL20 (sz v) v (20 + sz v + (cS).μ) (nth tlX [] (20 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] ++ ([20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] ++ ([50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] ++ ([90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] ++ ([135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] ++ ([198])))))) (chkL_app cS20_0 (chkL_app cS20_1 (chkL_app cS20_2 (chkL_app cS20_3 (chkL_app cS20_4 (cS20_5)))))) (by decide +kernel)

theorem cS21_0 : chkL tlX cS XL21 21 [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] = true := by decide +kernel
theorem cS21_1 : chkL tlX cS XL21 21 [27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] = true := by decide +kernel
theorem cS21_2 : chkL tlX cS XL21 21 [64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] = true := by decide +kernel
theorem cS21_3 : chkL tlX cS XL21 21 [135,136,137,144,145,153,180,181,189] = true := by decide +kernel
theorem rcS21 : ∀ v < 225, 21 + sz v + (cS).μ ≤ 26 → chkR cS XL21 (sz v) v (21 + sz v + (cS).μ) (nth tlX [] (21 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] ++ ([27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] ++ ([64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] ++ ([135,136,137,144,145,153,180,181,189])))) (chkL_app cS21_0 (chkL_app cS21_1 (chkL_app cS21_2 (cS21_3)))) (by decide +kernel)

theorem cS22_0 : chkL tlX cS XL22 22 [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] = true := by decide +kernel
theorem cS22_1 : chkL tlX cS XL22 22 [45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] = true := by decide +kernel
theorem cS22_2 : chkL tlX cS XL22 22 [108,135,136,144,180] = true := by decide +kernel
theorem rcS22 : ∀ v < 225, 22 + sz v + (cS).μ ≤ 26 → chkR cS XL22 (sz v) v (22 + sz v + (cS).μ) (nth tlX [] (22 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] ++ ([45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] ++ ([108,135,136,144,180]))) (chkL_app cS22_0 (chkL_app cS22_1 (cS22_2))) (by decide +kernel)

theorem cS23_0 : chkL tlX cS XL23 23 [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] = true := by decide +kernel
theorem cS23_1 : chkL tlX cS XL23 23 [63,90,91,99,135] = true := by decide +kernel
theorem rcS23 : ∀ v < 225, 23 + sz v + (cS).μ ≤ 26 → chkR cS XL23 (sz v) v (23 + sz v + (cS).μ) (nth tlX [] (23 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] ++ ([63,90,91,99,135])) (chkL_app cS23_0 (cS23_1)) (by decide +kernel)

theorem cS24_0 : chkL tlX cS XL24 24 [0,1,2,9,10,18,45,46,54,90] = true := by decide +kernel
theorem rcS24 : ∀ v < 225, 24 + sz v + (cS).μ ≤ 26 → chkR cS XL24 (sz v) v (24 + sz v + (cS).μ) (nth tlX [] (24 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,2,9,10,18,45,46,54,90]) (cS24_0) (by decide +kernel)

theorem cS25_0 : chkL tlX cS XL25 25 [0,1,9,45] = true := by decide +kernel
theorem rcS25 : ∀ v < 225, 25 + sz v + (cS).μ ≤ 26 → chkR cS XL25 (sz v) v (25 + sz v + (cS).μ) (nth tlX [] (25 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0,1,9,45]) (cS25_0) (by decide +kernel)

theorem cS26_0 : chkL tlX cS XL26 26 [0] = true := by decide +kernel
theorem rcS26 : ∀ v < 225, 26 + sz v + (cS).μ ≤ 26 → chkR cS XL26 (sz v) v (26 + sz v + (cS).μ) (nth tlX [] (26 + sz v + (cS).μ)) = true :=
  chkL_ok (vs := [0]) (cS26_0) (by decide +kernel)

end Chess.R5.T.Typ.Cf
