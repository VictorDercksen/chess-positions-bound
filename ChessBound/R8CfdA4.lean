import ChessBound.R8CfEnd
/-! # Colour-free rows, `dA`: two marked men, all types but `bO`, 17 to 24 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cg
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem dA17_0 : chkL tlE dA XL17 17 [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] = true := by decide +kernel
theorem dA17_1 : chkL tlE dA XL17 17 [18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] = true := by decide +kernel
theorem dA17_2 : chkL tlE dA XL17 17 [45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] = true := by decide +kernel
theorem dA17_3 : chkL tlE dA XL17 17 [65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] = true := by decide +kernel
theorem dA17_4 : chkL tlE dA XL17 17 [95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] = true := by decide +kernel
theorem dA17_5 : chkL tlE dA XL17 17 [135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] = true := by decide +kernel
theorem dA17_6 : chkL tlE dA XL17 17 [180,181,182,183,189,190,191,198,199,207] = true := by decide +kernel
theorem rdA17 : ∀ v < 225, 17 + sz v + (dA).μ ≤ 26 → chkR dA XL17 (sz v) v (17 + sz v + (dA).μ) (nth tlE [] (17 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] ++ ([18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] ++ ([45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] ++ ([65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] ++ ([95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] ++ ([135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] ++ ([180,181,182,183,189,190,191,198,199,207]))))))) (chkL_app dA17_0 (chkL_app dA17_1 (chkL_app dA17_2 (chkL_app dA17_3 (chkL_app dA17_4 (chkL_app dA17_5 (dA17_6))))))) (by decide +kernel)

theorem dA18_0 : chkL tlE dA XL18 18 [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] = true := by decide +kernel
theorem dA18_1 : chkL tlE dA XL18 18 [20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] = true := by decide +kernel
theorem dA18_2 : chkL tlE dA XL18 18 [50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] = true := by decide +kernel
theorem dA18_3 : chkL tlE dA XL18 18 [90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] = true := by decide +kernel
theorem dA18_4 : chkL tlE dA XL18 18 [135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] = true := by decide +kernel
theorem dA18_5 : chkL tlE dA XL18 18 [198] = true := by decide +kernel
theorem rdA18 : ∀ v < 225, 18 + sz v + (dA).μ ≤ 26 → chkR dA XL18 (sz v) v (18 + sz v + (dA).μ) (nth tlE [] (18 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] ++ ([20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] ++ ([50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] ++ ([90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] ++ ([135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] ++ ([198])))))) (chkL_app dA18_0 (chkL_app dA18_1 (chkL_app dA18_2 (chkL_app dA18_3 (chkL_app dA18_4 (dA18_5)))))) (by decide +kernel)

theorem dA19_0 : chkL tlE dA XL19 19 [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] = true := by decide +kernel
theorem dA19_1 : chkL tlE dA XL19 19 [27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] = true := by decide +kernel
theorem dA19_2 : chkL tlE dA XL19 19 [64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] = true := by decide +kernel
theorem dA19_3 : chkL tlE dA XL19 19 [135,136,137,144,145,153,180,181,189] = true := by decide +kernel
theorem rdA19 : ∀ v < 225, 19 + sz v + (dA).μ ≤ 26 → chkR dA XL19 (sz v) v (19 + sz v + (dA).μ) (nth tlE [] (19 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] ++ ([27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] ++ ([64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] ++ ([135,136,137,144,145,153,180,181,189])))) (chkL_app dA19_0 (chkL_app dA19_1 (chkL_app dA19_2 (dA19_3)))) (by decide +kernel)

theorem dA20_0 : chkL tlE dA XL20 20 [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] = true := by decide +kernel
theorem dA20_1 : chkL tlE dA XL20 20 [45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] = true := by decide +kernel
theorem dA20_2 : chkL tlE dA XL20 20 [108,135,136,144,180] = true := by decide +kernel
theorem rdA20 : ∀ v < 225, 20 + sz v + (dA).μ ≤ 26 → chkR dA XL20 (sz v) v (20 + sz v + (dA).μ) (nth tlE [] (20 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] ++ ([45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] ++ ([108,135,136,144,180]))) (chkL_app dA20_0 (chkL_app dA20_1 (dA20_2))) (by decide +kernel)

theorem dA21_0 : chkL tlE dA XL21 21 [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] = true := by decide +kernel
theorem dA21_1 : chkL tlE dA XL21 21 [63,90,91,99,135] = true := by decide +kernel
theorem rdA21 : ∀ v < 225, 21 + sz v + (dA).μ ≤ 26 → chkR dA XL21 (sz v) v (21 + sz v + (dA).μ) (nth tlE [] (21 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] ++ ([63,90,91,99,135])) (chkL_app dA21_0 (dA21_1)) (by decide +kernel)

theorem dA22_0 : chkL tlE dA XL22 22 [0,1,2,9,10,18,45,46,54,90] = true := by decide +kernel
theorem rdA22 : ∀ v < 225, 22 + sz v + (dA).μ ≤ 26 → chkR dA XL22 (sz v) v (22 + sz v + (dA).μ) (nth tlE [] (22 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [0,1,2,9,10,18,45,46,54,90]) (dA22_0) (by decide +kernel)

theorem dA23_0 : chkL tlE dA XL23 23 [0,1,9,45] = true := by decide +kernel
theorem rdA23 : ∀ v < 225, 23 + sz v + (dA).μ ≤ 26 → chkR dA XL23 (sz v) v (23 + sz v + (dA).μ) (nth tlE [] (23 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [0,1,9,45]) (dA23_0) (by decide +kernel)

theorem dA24_0 : chkL tlE dA XL24 24 [0] = true := by decide +kernel
theorem rdA24 : ∀ v < 225, 24 + sz v + (dA).μ ≤ 26 → chkR dA XL24 (sz v) v (24 + sz v + (dA).μ) (nth tlE [] (24 + sz v + (dA).μ)) = true :=
  chkL_ok (vs := [0]) (dA24_0) (by decide +kernel)

end Chess.R5.T.Typ.Cg
