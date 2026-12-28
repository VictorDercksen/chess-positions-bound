import ChessBound.R6CfEnd
/-! # Colour-free rows, `dQ`: one marked man and a pawn, 18 to 25 officers without a class at `D`'s king (generated) -/
namespace Chess.R5.T.Typ.Cf
open Typ

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
set_option Elab.async false

theorem dQ18_0 : chkL tlE dQ XL18 18 [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] = true := by decide +kernel
theorem dQ18_1 : chkL tlE dQ XL18 18 [18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] = true := by decide +kernel
theorem dQ18_2 : chkL tlE dQ XL18 18 [45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] = true := by decide +kernel
theorem dQ18_3 : chkL tlE dQ XL18 18 [65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] = true := by decide +kernel
theorem dQ18_4 : chkL tlE dQ XL18 18 [95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] = true := by decide +kernel
theorem dQ18_5 : chkL tlE dQ XL18 18 [135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] = true := by decide +kernel
theorem dQ18_6 : chkL tlE dQ XL18 18 [180,181,182,183,189,190,191,198,199,207] = true := by decide +kernel
theorem rdQ18 : ∀ v < 225, 18 + sz v + (dQ).μ ≤ 26 → chkR dQ XL18 (sz v) v (18 + sz v + (dQ).μ) (nth tlE [] (18 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15] ++ ([18,19,20,21,22,23,27,28,29,30,31,36,37,38,39] ++ ([45,46,47,48,49,50,51,54,55,56,57,58,59,63,64] ++ ([65,66,67,72,73,74,75,81,82,83,90,91,92,93,94] ++ ([95,99,100,101,102,103,108,109,110,111,117,118,119,126,127] ++ ([135,136,137,138,139,144,145,146,147,153,154,155,162,163,171] ++ ([180,181,182,183,189,190,191,198,199,207]))))))) (chkL_app dQ18_0 (chkL_app dQ18_1 (chkL_app dQ18_2 (chkL_app dQ18_3 (chkL_app dQ18_4 (chkL_app dQ18_5 (dQ18_6))))))) (by decide +kernel)

theorem dQ19_0 : chkL tlE dQ XL19 19 [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] = true := by decide +kernel
theorem dQ19_1 : chkL tlE dQ XL19 19 [20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] = true := by decide +kernel
theorem dQ19_2 : chkL tlE dQ XL19 19 [50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] = true := by decide +kernel
theorem dQ19_3 : chkL tlE dQ XL19 19 [90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] = true := by decide +kernel
theorem dQ19_4 : chkL tlE dQ XL19 19 [135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] = true := by decide +kernel
theorem dQ19_5 : chkL tlE dQ XL19 19 [198] = true := by decide +kernel
theorem rdQ19 : ∀ v < 225, 19 + sz v + (dQ).μ ≤ 26 → chkR dQ XL19 (sz v) v (19 + sz v + (dQ).μ) (nth tlE [] (19 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,6,9,10,11,12,13,14,18,19] ++ ([20,21,22,27,28,29,30,36,37,38,45,46,47,48,49] ++ ([50,54,55,56,57,58,63,64,65,66,72,73,74,81,82] ++ ([90,91,92,93,94,99,100,101,102,108,109,110,117,118,126] ++ ([135,136,137,138,144,145,146,153,154,162,180,181,182,189,190] ++ ([198])))))) (chkL_app dQ19_0 (chkL_app dQ19_1 (chkL_app dQ19_2 (chkL_app dQ19_3 (chkL_app dQ19_4 (dQ19_5)))))) (by decide +kernel)

theorem dQ20_0 : chkL tlE dQ XL20 20 [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] = true := by decide +kernel
theorem dQ20_1 : chkL tlE dQ XL20 20 [27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] = true := by decide +kernel
theorem dQ20_2 : chkL tlE dQ XL20 20 [64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] = true := by decide +kernel
theorem dQ20_3 : chkL tlE dQ XL20 20 [135,136,137,144,145,153,180,181,189] = true := by decide +kernel
theorem rdQ20 : ∀ v < 225, 20 + sz v + (dQ).μ ≤ 26 → chkR dQ XL20 (sz v) v (20 + sz v + (dQ).μ) (nth tlE [] (20 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,5,9,10,11,12,13,18,19,20,21] ++ ([27,28,29,36,37,45,46,47,48,49,54,55,56,57,63] ++ ([64,65,72,73,81,90,91,92,93,99,100,101,108,109,117] ++ ([135,136,137,144,145,153,180,181,189])))) (chkL_app dQ20_0 (chkL_app dQ20_1 (chkL_app dQ20_2 (dQ20_3)))) (by decide +kernel)

theorem dQ21_0 : chkL tlE dQ XL21 21 [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] = true := by decide +kernel
theorem dQ21_1 : chkL tlE dQ XL21 21 [45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] = true := by decide +kernel
theorem dQ21_2 : chkL tlE dQ XL21 21 [108,135,136,144,180] = true := by decide +kernel
theorem rdQ21 : ∀ v < 225, 21 + sz v + (dQ).μ ≤ 26 → chkR dQ XL21 (sz v) v (21 + sz v + (dQ).μ) (nth tlE [] (21 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,4,9,10,11,12,18,19,20,27,28,36] ++ ([45,46,47,48,54,55,56,63,64,72,90,91,92,99,100] ++ ([108,135,136,144,180]))) (chkL_app dQ21_0 (chkL_app dQ21_1 (dQ21_2))) (by decide +kernel)

theorem dQ22_0 : chkL tlE dQ XL22 22 [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] = true := by decide +kernel
theorem dQ22_1 : chkL tlE dQ XL22 22 [63,90,91,99,135] = true := by decide +kernel
theorem rdQ22 : ∀ v < 225, 22 + sz v + (dQ).μ ≤ 26 → chkR dQ XL22 (sz v) v (22 + sz v + (dQ).μ) (nth tlE [] (22 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,3,9,10,11,18,19,27,45,46,47,54,55] ++ ([63,90,91,99,135])) (chkL_app dQ22_0 (dQ22_1)) (by decide +kernel)

theorem dQ23_0 : chkL tlE dQ XL23 23 [0,1,2,9,10,18,45,46,54,90] = true := by decide +kernel
theorem rdQ23 : ∀ v < 225, 23 + sz v + (dQ).μ ≤ 26 → chkR dQ XL23 (sz v) v (23 + sz v + (dQ).μ) (nth tlE [] (23 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [0,1,2,9,10,18,45,46,54,90]) (dQ23_0) (by decide +kernel)

theorem dQ24_0 : chkL tlE dQ XL24 24 [0,1,9,45] = true := by decide +kernel
theorem rdQ24 : ∀ v < 225, 24 + sz v + (dQ).μ ≤ 26 → chkR dQ XL24 (sz v) v (24 + sz v + (dQ).μ) (nth tlE [] (24 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [0,1,9,45]) (dQ24_0) (by decide +kernel)

theorem dQ25_0 : chkL tlE dQ XL25 25 [0] = true := by decide +kernel
theorem rdQ25 : ∀ v < 225, 25 + sz v + (dQ).μ ≤ 26 → chkR dQ XL25 (sz v) v (25 + sz v + (dQ).μ) (nth tlE [] (25 + sz v + (dQ).μ)) = true :=
  chkL_ok (vs := [0]) (dQ25_0) (by decide +kernel)

end Chess.R5.T.Typ.Cf
