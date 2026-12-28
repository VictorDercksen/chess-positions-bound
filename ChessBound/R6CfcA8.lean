import ChessBound.R6CfEnd
/-! # Colour-free rows, `cA`: two marked men, all types but `bO`, 17 to 24 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem cA17_0 : chkL tlX cA XL17 17 [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] = true := by decide +kernel
theorem cA17_1 : chkL tlX cA XL17 17 [18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] = true := by decide +kernel
theorem cA17_2 : chkL tlX cA XL17 17 [45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] = true := by decide +kernel
theorem cA17_3 : chkL tlX cA XL17 17 [65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] = true := by decide +kernel
theorem cA17_4 : chkL tlX cA XL17 17 [95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] = true := by decide +kernel
theorem cA17_5 : chkL tlX cA XL17 17 [135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] = true := by decide +kernel
theorem cA17_6 : chkL tlX cA XL17 17 [180,181,182,183,189,190,191,198,199,207] = true := by decide +kernel
theorem rcA17 : ∀ v < 225, 17 + sz v + (cA).μ ≤ 26 → chkR cA XL17 (sz v) v (17 + sz v + (cA).μ) (nth tlX [] (17 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] ++ ([18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] ++ ([45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] ++ ([65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] ++ ([95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] ++ ([135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] ++ ([180,181,182,183,189,190,191,198,199,207]))))))) (chkL_app cA17_0 (chkL_app cA17_1 (chkL_app cA17_2 (chkL_app cA17_3 (chkL_app cA17_4 (chkL_app cA17_5 (cA17_6))))))) (by decide +kernel)

theorem cA18_0 : chkL tlX cA XL18 18 [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] = true := by decide +kernel
theorem cA18_1 : chkL tlX cA XL18 18 [20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] = true := by decide +kernel
theorem cA18_2 : chkL tlX cA XL18 18 [50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] = true := by decide +kernel
theorem cA18_3 : chkL tlX cA XL18 18 [90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] = true := by decide +kernel
theorem cA18_4 : chkL tlX cA XL18 18 [135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] = true := by decide +kernel
theorem cA18_5 : chkL tlX cA XL18 18 [198] = true := by decide +kernel
theorem rcA18 : ∀ v < 225, 18 + sz v + (cA).μ ≤ 26 → chkR cA XL18 (sz v) v (18 + sz v + (cA).μ) (nth tlX [] (18 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] ++ ([20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] ++ ([50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] ++ ([90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] ++ ([135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] ++ ([198])))))) (chkL_app cA18_0 (chkL_app cA18_1 (chkL_app cA18_2 (chkL_app cA18_3 (chkL_app cA18_4 (cA18_5)))))) (by decide +kernel)

theorem cA19_0 : chkL tlX cA XL19 19 [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] = true := by decide +kernel
theorem cA19_1 : chkL tlX cA XL19 19 [27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] = true := by decide +kernel
theorem cA19_2 : chkL tlX cA XL19 19 [64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] = true := by decide +kernel
theorem cA19_3 : chkL tlX cA XL19 19 [135,136,137,144,145,153,180,181,189] = true := by decide +kernel
theorem rcA19 : ∀ v < 225, 19 + sz v + (cA).μ ≤ 26 → chkR cA XL19 (sz v) v (19 + sz v + (cA).μ) (nth tlX [] (19 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] ++ ([27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] ++ ([64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] ++ ([135,136,137,144,145,153,180,181,189])))) (chkL_app cA19_0 (chkL_app cA19_1 (chkL_app cA19_2 (cA19_3)))) (by decide +kernel)

theorem cA20_0 : chkL tlX cA XL20 20 [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] = true := by decide +kernel
theorem cA20_1 : chkL tlX cA XL20 20 [45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] = true := by decide +kernel
theorem cA20_2 : chkL tlX cA XL20 20 [108,135,136,144,180] = true := by decide +kernel
theorem rcA20 : ∀ v < 225, 20 + sz v + (cA).μ ≤ 26 → chkR cA XL20 (sz v) v (20 + sz v + (cA).μ) (nth tlX [] (20 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] ++ ([45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] ++ ([108,135,136,144,180]))) (chkL_app cA20_0 (chkL_app cA20_1 (cA20_2))) (by decide +kernel)

theorem cA21_0 : chkL tlX cA XL21 21 [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] = true := by decide +kernel
theorem cA21_1 : chkL tlX cA XL21 21 [63,90,91,99,135] = true := by decide +kernel
theorem rcA21 : ∀ v < 225, 21 + sz v + (cA).μ ≤ 26 → chkR cA XL21 (sz v) v (21 + sz v + (cA).μ) (nth tlX [] (21 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] ++ ([63,90,91,99,135])) (chkL_app cA21_0 (cA21_1)) (by decide +kernel)

theorem cA22_0 : chkL tlX cA XL22 22 [0,1,2,9,10,18,45,46,54,90] = true := by decide +kernel
theorem rcA22 : ∀ v < 225, 22 + sz v + (cA).μ ≤ 26 → chkR cA XL22 (sz v) v (22 + sz v + (cA).μ) (nth tlX [] (22 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,2,9,10,18,45,46,54,90]) (cA22_0) (by decide +kernel)

theorem cA23_0 : chkL tlX cA XL23 23 [0,1,9,45] = true := by decide +kernel
theorem rcA23 : ∀ v < 225, 23 + sz v + (cA).μ ≤ 26 → chkR cA XL23 (sz v) v (23 + sz v + (cA).μ) (nth tlX [] (23 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0,1,9,45]) (cA23_0) (by decide +kernel)

theorem cA24_0 : chkL tlX cA XL24 24 [0] = true := by decide +kernel
theorem rcA24 : ∀ v < 225, 24 + sz v + (cA).μ ≤ 26 → chkR cA XL24 (sz v) v (24 + sz v + (cA).μ) (nth tlX [] (24 + sz v + (cA).μ)) = true :=
  chkL_ok (vs := [0]) (cA24_0) (by decide +kernel)

end Chess.R5.T.Typ.Cf
